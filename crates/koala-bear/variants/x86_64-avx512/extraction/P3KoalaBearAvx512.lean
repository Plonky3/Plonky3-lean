/-
The Lean model of KoalaBear's AVX-512 parameters: hax's extraction of p3-koala-bear
for x86_64 with AVX-512F (crates/koala-bear/crate.toml, `[[variant]]`), in
`P3KoalaBearAvx512/Extraction/`, rooted at the `MontyParametersAVX512` and
`PackedMontyParameters` impls for `KoalaBearParameters`. Its namespace is
`p3_koala_bear_avx512`; the traits are P3Monty31Avx512's, and `KoalaBearParameters`
and its `MontyParameters` constants are P3KoalaBear's, by the bindings in
`P3KoalaBearAvx512/Assumptions/`.
-/
module

public import P3KoalaBearAvx512.Extraction

@[expose] public section
