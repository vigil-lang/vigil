//! The standard library, embedded in the compiler.

macro_rules! module {
    ($path:literal, $file:literal) => {
        (
            $path,
            concat!("<std>/", $file),
            include_str!(concat!("../../../../std/", $file)),
        )
    };
}

pub const MODULES: &[(&str, &str, &str)] = &[
    module!("std.bpf", "bpf.vg"),
    module!("std.debug", "debug.vg"),
    module!("std.fixed", "fixed.vg"),
    module!("std.ml", "ml.vg"),
    module!("std.ml.features", "ml/features.vg"),
    module!("std.ml.tensor", "ml/tensor.vg"),
    module!("std.net", "net.vg"),
    module!("std.sketch", "sketch.vg"),
    module!("std.testing", "testing.vg"),
];
