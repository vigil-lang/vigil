//! Prints the program generated from a fuzzing seed, as Vigil or as Core JSON.

fn main() {
    let seed: u64 = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    let mut rng = vigil_core::generate::Rng(0x9E37_79B9_7F4A_7C15 ^ seed.wrapping_mul(0x2545_F491));
    let core = vigil_core::generate::program(&mut rng, Default::default());
    if std::env::args().any(|a| a == "--json") {
        println!("{}", serde_json::to_string(&core).unwrap());
    } else {
        print!("{}", vigil_core::print::print(&core));
    }
}
