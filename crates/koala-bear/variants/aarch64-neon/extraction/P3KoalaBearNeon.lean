/-
The Lean model of KoalaBear's NEON parameters: hax's extraction of p3-koala-bear
for AArch64 (crates/koala-bear/crate.toml, `[[variant]]`), in
`P3KoalaBearNeon/Extraction/`, rooted at the `MontyParametersNeon` and
`PackedMontyParameters` impls for `KoalaBearParameters`. Its namespace is
`p3_koala_bear_neon`; the traits are P3Monty31Neon's, and `KoalaBearParameters`
and its `MontyParameters` constants are P3KoalaBear's, by the bindings in
`P3KoalaBearNeon/Assumptions/`.
-/
module

public import P3KoalaBearNeon.Extraction

@[expose] public section
