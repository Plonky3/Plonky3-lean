# BabyBear: scalar path verification progress

| Part of the path | Status | Against |
|---|---|---|
| Constants: `PRIME`, `MONTY_*`, two-adic tables, generator, root of x⁷ | ✅ claimed | extracted code |
| `new`, `new_array`, `new_2d_array` | ✅ claimed | extracted code |
| `+`, `−`, `×`, `neg` | ✅ claimed | extracted code (#8) |
| `halve`, conversions (`from_int` and `from_canonical_checked` for all 6 widths), `as_canonical_*`, `ONE`/`TWO`/`NEG_ONE`/`GENERATOR` | ✅ claimed, generically for any valid monty-31 prime (#7) | extracted code (#14) |
| Reductions: `monty_reduce`, `large_monty_reduce`, `monty_reduce_u128`, `to_monty_*` | ✅ claimed (#7) | extracted code |
| **Inversion** (`try_inverse`), `mul_2exp_u64`, `div_2exp_u64`, `square`, `exp_u64` | ✅ claimed (#7) | **hand copies**, because the extractor can't model what they call (aeneas issue 9) |
| Extension constants: W, `DTH_ROOT`, two-adicity, generators for degrees 4, 5, 8 | ✅ claimed | CompPoly's `Ext` (#16) |
| `dot_product` (`N <= 2^34`), `sum_array` (`N <= 2^33`), every arm | ✅ claimed, proved for any valid monty-31 prime (`p >= 2^30` for `dot_product`'s `N >= 9` arm) | extracted code; the large-`N` arms from the index-loop bodies of pre-patches `monty-31/050` and `060`, tested equal to the originals |
| `Sum`/`Product` impls | ❌ | iterator adapters the toolchain can't handle (extractor issue 30); `sum_array`'s large-`N` arm is claimed through a rewrite of `Sum`'s body, not the impl itself |
| Extension **arithmetic** (mul, square, inverse, Frobenius) | ❌ | blocked: p3-field (aeneas issue 9) |
| Exponentiation chain `exp_1725656503` | ❌ opaque | blocked: p3-field |
| `sqrt`, `batch_inverse` | ❌ | p3-field, plus `BigUint` and rayon |
| Poseidon2 internal matrix: `internal_layer_mat_mul` at widths 16, 24, 32 | ✅ claimed: entries `1..` of `(J + Diag(V)) · s`, for any ring dictionary that computes in a field | extracted code, as written; spec in `Plonky3Lean/Spec/Poseidon2.lean` (from the Poseidon2 paper; `V` from the code's comments) |
| Poseidon2 permutation: external layer, rounds, S-box, `permute_mut` | ❌ (constants and length assertions only) | blocked by the extractor (issue 32): the layers need `MontyField31`'s trait dictionary (issue 9), the S-box is p3-field's, `Poseidon2::new` is assumed. A spec of the permutation is written; nothing is proved against it |
| Poseidon1, MDS | ❌ (constants and length assertions only) | iterators; needs a spec |

# SIMD backends

Claimed for AVX2, NEON and AVX-512: packed `Add`, `Sub`, `Mul`, `Neg` and the `halve_*` kernels are lane-wise the scalar operations; and, for AVX2, the dot-product kernels `dot_product_2` and `dot_product_4` to `_8` (`Plonky3Lean/Claims/BabyBear/{Avx2,Neon,Avx512}.lean`), against the intrinsic models in `arch/` (`TRUST.md`).

Not claimed: every other packed operation, including the packed Poseidon1/2 layers, the packed extension arithmetic and the DFT kernels.
