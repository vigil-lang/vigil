//! Target profiles: the kernel features and verifier limits of a project.

use std::fmt;

use crate::arch::Arch;
use crate::version::KernelVersion;

pub const MIN_SUPPORTED: KernelVersion = KernelVersion::new(5, 3);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Feature {
    BoundedLoops,

    RingBuf,

    ProbeReadKernel,

    Kfuncs,

    BpfLoop,

    CpuV4,
}

impl Feature {
    pub const ALL: [Feature; 6] = [
        Feature::BoundedLoops,
        Feature::ProbeReadKernel,
        Feature::RingBuf,
        Feature::Kfuncs,
        Feature::BpfLoop,
        Feature::CpuV4,
    ];

    pub const fn since(self) -> KernelVersion {
        match self {
            Feature::BoundedLoops => KernelVersion::new(5, 3),
            Feature::ProbeReadKernel => KernelVersion::new(5, 5),
            Feature::RingBuf => KernelVersion::new(5, 8),
            Feature::Kfuncs => KernelVersion::new(5, 13),
            Feature::BpfLoop => KernelVersion::new(5, 17),
            Feature::CpuV4 => KernelVersion::new(6, 6),
        }
    }

    pub const fn of_helper(number: u32) -> Option<Feature> {
        match number {
            112..=115 => Some(Feature::ProbeReadKernel),

            130..=134 => Some(Feature::RingBuf),
            181 => Some(Feature::BpfLoop),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Feature::BoundedLoops => "bounded-loops",
            Feature::ProbeReadKernel => "probe_read_kernel",
            Feature::RingBuf => "ringbuf",
            Feature::Kfuncs => "kfuncs",
            Feature::BpfLoop => "bpf_loop",
            Feature::CpuV4 => "cpu-v4",
        }
    }
}

impl fmt::Display for Feature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub max_insns: u32,

    pub stack_bytes: u32,

    pub max_call_depth: u32,

    pub max_tail_calls: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Profile {
    kernels: Vec<KernelVersion>,
    privileged: bool,
    arch: Arch,
}

impl Profile {
    pub fn new(mut kernels: Vec<KernelVersion>, privileged: bool) -> Option<Self> {
        kernels.sort();
        kernels.dedup();
        match kernels.first() {
            Some(&oldest) if oldest >= MIN_SUPPORTED => Some(Profile {
                kernels,
                privileged,
                arch: Arch::host(),
            }),
            _ => None,
        }
    }

    pub fn default_profile() -> Self {
        Profile {
            kernels: vec![KernelVersion::new(6, 1)],
            privileged: true,
            arch: Arch::host(),
        }
    }

    pub fn with_arch(self, arch: Arch) -> Self {
        Profile { arch, ..self }
    }

    pub fn arch(&self) -> Arch {
        self.arch
    }

    pub fn kernels(&self) -> &[KernelVersion] {
        &self.kernels
    }

    pub fn privileged(&self) -> bool {
        self.privileged
    }

    pub fn baseline(&self) -> KernelVersion {
        self.kernels[0]
    }

    pub fn supports(&self, feature: Feature) -> bool {
        self.baseline() >= feature.since()
    }

    pub fn features(&self) -> impl Iterator<Item = Feature> + '_ {
        Feature::ALL.into_iter().filter(|&f| self.supports(f))
    }

    pub fn limits(&self) -> Limits {
        Limits {
            max_insns: if self.privileged { 1_000_000 } else { 4096 },
            stack_bytes: 512,
            max_call_depth: 8,

            max_tail_calls: if self.baseline() >= KernelVersion::new(5, 17) {
                33
            } else {
                32
            },
        }
    }
}

impl fmt::Display for Profile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names: Vec<_> = self.kernels.iter().map(ToString::to_string).collect();
        write!(f, "{}", names.join(", "))?;
        if !self.privileged {
            write!(f, " (unprivileged)")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(major: u32, minor: u32) -> KernelVersion {
        KernelVersion::new(major, minor)
    }

    #[test]
    fn baseline_is_the_oldest_kernel() {
        let profile = Profile::new(vec![v(6, 8), v(5, 15), v(6, 1), v(5, 15)], true).unwrap();
        assert_eq!(profile.kernels(), [v(5, 15), v(6, 1), v(6, 8)]);
        assert_eq!(profile.baseline(), v(5, 15));
    }

    #[test]
    fn features_follow_the_baseline() {
        let profile = Profile::new(vec![v(5, 15), v(6, 8)], true).unwrap();
        let features: Vec<_> = profile.features().collect();
        assert_eq!(
            features,
            [
                Feature::BoundedLoops,
                Feature::ProbeReadKernel,
                Feature::RingBuf,
                Feature::Kfuncs
            ]
        );
        assert!(!profile.supports(Feature::BpfLoop));
        assert!(
            Profile::new(vec![v(5, 17)], true)
                .unwrap()
                .supports(Feature::BpfLoop)
        );
    }

    #[test]
    fn helpers_newer_than_the_minimum() {
        assert_eq!(Feature::of_helper(114), Some(Feature::ProbeReadKernel));
        assert_eq!(Feature::of_helper(130), Some(Feature::RingBuf));
        assert_eq!(Feature::of_helper(134), Some(Feature::RingBuf));
        assert_eq!(Feature::of_helper(181), Some(Feature::BpfLoop));
        assert_eq!(Feature::of_helper(14), None);
        assert_eq!(Feature::of_helper(112), Some(Feature::ProbeReadKernel));
        assert_eq!(Feature::of_helper(111), None);
        assert_eq!(Feature::of_helper(135), None);
    }

    #[test]
    fn rejects_empty_and_too_old_profiles() {
        assert_eq!(Profile::new(vec![], true), None);
        assert_eq!(Profile::new(vec![v(4, 19), v(6, 1)], true), None);
        assert!(Profile::new(vec![MIN_SUPPORTED], true).is_some());
    }

    #[test]
    fn limits_depend_on_privileges_and_version() {
        let old = Profile::new(vec![v(5, 10)], false).unwrap().limits();
        assert_eq!(old.max_insns, 4096);
        assert_eq!(old.max_tail_calls, 32);
        let new = Profile::new(vec![v(6, 1)], true).unwrap().limits();
        assert_eq!(new.max_insns, 1_000_000);
        assert_eq!(new.max_tail_calls, 33);
        assert_eq!(new.stack_bytes, 512);
    }
}
