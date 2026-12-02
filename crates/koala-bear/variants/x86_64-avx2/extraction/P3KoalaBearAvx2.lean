/-
The Lean model of KoalaBear's AVX2 parameters: hax's extraction of p3-koala-bear
for x86_64 with AVX2 (crates/koala-bear/crate.toml, `[[variant]]`), in
`P3KoalaBearAvx2/Extraction/`, rooted at the `MontyParametersAVX2` and
`PackedMontyParameters` impls for `KoalaBearParameters`. Its namespace is
`p3_koala_bear_avx2`; the traits are P3Monty31Avx2's, and `KoalaBearParameters`
and its `MontyParameters` constants are P3KoalaBear's, by the bindings in
`P3KoalaBearAvx2/Assumptions/`.
-/
module

public import P3KoalaBearAvx2.Extraction

@[expose] public section
