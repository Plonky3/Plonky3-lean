# What is trusted

Everything that, if wrong, could make a claim in `Plonky3Lean.Claims` false
without a Lean error. The layers below are shared by every crate. The per-crate
ones, each crate's `opaque` declarations, its transcriptions (`[[mirror]]`
entries, in stubs and alongside scoped extractions) and its patches, are listed
in the generated [`STATUS.md`](STATUS.md), with the number of claims that rest
on each transcription.

## 1. The Lean kernel and toolchain

Pinned in `lean-toolchain` to an official `leanprover/lean4` release. Claims are
checked by the kernel. Where a proof uses `native_decide`, the compiled evaluator
is trusted as well, and the claim's axioms in `claims.toml` show
`Lean.ofReduceBool`.

## 2. The Lean libraries the generated code imports

`Aeneas` (`cryspen/aeneas`, `backends/lean`) and `CoreModels`
(`cryspen/hax-lean`), at the `rev`s pinned in `lakefile.toml`. `Aeneas` defines
the Lean meaning of Rust: `RustM`, the integer types, arrays and slices, and the
`⦃ ⦄` specification logic. `CoreModels` defines the models of `core` and `alloc`.
Every model is only as faithful as these definitions. Both are pinned to exactly
what the hax release in `toolchain.toml` resolves, since the generated files and
the libraries that interpret them must come from one aeneas build. `HaxExt.lean`
fills the gaps in them, and is trusted in the same way.

## 3. The extractor

`cargo hax into lean`, which runs [Charon](https://github.com/AeneasVerif/charon)
and [Aeneas](https://github.com/AeneasVerif/aeneas), at the hax release and the
charon and aeneas builds pinned in `toolchain.toml`. Trusted to translate Rust
faithfully and not to drop items silently. It does not always manage the
second: [`docs/extractor-issues.md`](docs/extractor-issues.md) lists the cases
found so far and how each is worked around. This is the layer least open to
mechanical checking.

The charon flags in `toolchain.toml`'s `charon_args` restrict what is extracted
for every crate: `Debug` bodies become `opaque`, and serde is excluded.

Some bodies are extracted from a rewrite, not from the source: a pre-patch of
class `equiv-rewrite` gives the item a body the toolchain accepts, under the
extraction cfg, and a claim about the item is then a claim about that body.
That the rewrite computes what the original does is tested, not proved; each
such patch names its test and carries a mutation the test must catch
([`docs/patches.md`](docs/patches.md)), and `STATUS.md` lists them. BabyBear's
`sum_array` and `dot_product` claims rest on two of these, in p3-monty-31:

- **`monty-31/050`**: the arm of `sum_array` for `N >= 8` is
  `input.iter().copied().sum()`, which goes through the `Sum` impl and iterator
  adapters aeneas rejects (docs/extractor-issues.md 30). Under the extraction
  cfg the arm calls `hax_reshaped::sum_slice`, an index loop that adds the
  stored values in a `u64` and reduces once, as the `Sum` impl does.
- **`monty-31/060`**: the arm of `dot_product` for `N >= 9` walks
  `chunks(4)` of the two arrays with `zip`, `map` and `sum`. Under the
  extraction cfg it calls `hax_reshaped::dot_product_chunked`, the same
  computation with two index loops: runs of four products in a `u64`, the runs
  in a `u128`, one `monty_reduce_u128`.

The arms for smaller `N` are extracted as written. The two tests
(`baby-bear/tests/monty_31_pre_patch_050.rs` and `_060.rs`) compare the patched
functions with the unpatched methods, on BabyBear, at fixed and random lengths
and inputs.

The `dot_product` claim for `N >= 9` also uses `p >= 2^30`: `monty_reduce_u128`
is correct only for such primes (`Proofs/Field/Monty31/Reduce.lean`), and
nothing in p3-monty-31 checks it. BabyBear's prime satisfies it.

Extraction is target-scoped to `thumbv7em-none-eabi`. That target has no SIMD,
so the models are of the portable scalar paths. The exceptions are AVX2, NEON
and AVX-512: the `x86_64-avx2`, `aarch64-neon` and `x86_64-avx512` variants of
p3-field, p3-monty-31, p3-baby-bear and p3-koala-bear are extracted for x86_64
and AArch64 against models of the `core::arch` intrinsics (`arch/`), which are
trusted. Of that code, only BabyBear's and KoalaBear's packed `Add`, `Sub`,
`Mul`, `Neg` and `halve_avx2` / `halve_neon` / `halve_avx512`, and their AVX2
dot-product kernels `dot_product_2` and `dot_product_4` to `dot_product_8`, are
claimed (`Avx2.lean`, `Neon.lean` and `Avx512.lean` in
`Plonky3Lean/Claims/BabyBear/` and `Plonky3Lean/Claims/KoalaBear/`). The packed
code is p3-monty-31's, shared by the two fields: each field's claims rest on the
same proofs, at its own `PACKED_P` and `PACKED_MU`.
Nothing here describes the rest of these code paths.

KoalaBear's packed Poseidon2 layers call three intrinsics BabyBear's code does
not: `_mm256_mullo_epi32`, `_mm256_bslli_epi128` and `_mm512_mullo_epi32`. They
are modelled in `arch/` so that p3-koala-bear compiles against the models; no
claim reaches them. The two `mullo` models follow the Intrinsics Guide's
Operation for the masked form (`_mm256_mask_mullo_epi32`) without the mask, and
the `bslli` model follows the `VPSLLDQ` (VEX.256) Operation in Intel's Software
Developer's Manual, rather than each intrinsic's own Guide entry. The AVX2 two
are tested against the hardware and `_mm512_mullo_epi32` as the other AVX-512
models are (below).

The AVX2 and NEON models are reviewed against Intel's and Arm's pseudocode and
checked against the hardware by `arch/tests/`. **The AVX-512 models
(`arch/src/x86_64/avx512.rs`) are reviewed against Intel's pseudocode and
checked against the hardware only when a CI run gets an AVX-512 CPU.** GitHub's
x86 runners do not guarantee AVX-512, so `arch/tests/avx512.rs` and its
mutations (`arch/check-mutations.sh`) run where the CPU has it and are
otherwise skipped, with a warning on the run. A change to an AVX-512 model is
therefore checked against the hardware only once a run that includes it gets
such a runner; until then, a transcription error in it can make an AVX-512
claim false. Run under Miri instead, the same tests compare each model with
`core::arch`'s own Rust implementation of the intrinsic, which is a second model
rather than the hardware; they agree, and each recorded mutation but those of
`vpermi2d` and `vpermi2q`, which Miri does not implement, is caught there.

These variants also rest on stand-ins for the `asm!` blocks the extractor
rejects (docs/extractor-issues.md 213):

- **`confuse_compiler`** (NEON, pre-patch `monty-31/030`; AVX-512's
  `confuse_compiler` and `confuse_compiler_256`, `monty-31/040`): an
  optimisation barrier written as an empty `asm!` block. Under the extraction
  cfg it is the identity. That is its value, since the block's template is a
  comment and the code after it tells the compiler `y == x`, but the stand-in is
  trusted: the models say nothing about the code generation the barrier is there
  to affect.
- **The masked `vmovshdup`** (AVX-512's `mask_movehdup_epi32` and
  `mask_movehdup_epi32_256`, `monty-31/040`): the single instruction
  `vmovshdup dst{k}, a` with merge masking into `src`, written as `asm!` so that
  LLVM keeps that instruction. Under the extraction cfg it is
  `_mm512_mask_movehdup_ps(src, k, a)` (or the 256-bit form) on the vectors
  cast to floats and back, the intrinsic for that instruction. The stand-in is
  trusted to have the block's value: `mul` reaches it, so the AVX-512 `Mul`
  claims rest on it, and on that intrinsic's model.

## 4. Specification libraries

CompPoly and mathlib (later ArkLib) at the commits locked in
`lake-manifest.json`. Claims compare the models against these specifications,
and a wrong specification yields a wrong claim. Every field specification comes
from CompPoly; one CompPoly lacks is staged in [`ToCompPoly/`](ToCompPoly/README.md),
written as CompPoly code and upstreamed, and is trusted in the same way until
then. `Plonky3Lean.Spec`, which says how a model's values are read as elements
of those specifications, is in the same position. CODEOWNERS assigns both to the
Plonky3 maintainers.

**Poseidon2** is specified here, not in CompPoly: `Plonky3Lean/Spec/Poseidon2.lean`
is written from the Poseidon2 paper (Grassi, Khovratovich, Schofnegger,
[ePrint 2023/323](https://eprint.iacr.org/2023/323), Section 5 and Algorithm 1).
It has not been compared with a reference implementation or with test vectors,
and only one part of it is connected to code: the internal matrix
`J + Diag(V)`, through the three `internal_layer_mat_mul` claims
(`Plonky3Lean/Claims/BabyBear/Poseidon2.lean`). The rest (`permute`, the rounds,
the external matrix) has no claim stated against it, because the code that would
have to compute it does not extract (docs/extractor-issues.md 32); it is there
for the claims that will. The diagonal vectors `V` for BabyBear at widths 16, 24
and 32 are copied from the comments in `baby-bear/src/poseidon2.rs`, beside the
code they describe: there is no independent source for them, so the claims check
the code against its own documentation, and say nothing about whether these are
good matrices.

Those three claims are about code generic over `R: PrimeCharacteristicRing`,
and each assumes of the trait dictionary what `Spec.Poseidon2.Models` states:
that its `add`, `sub`, `add_assign`, `dup`, `double`, `halve` and
`div_2exp_u64` are the field operations. The model has no such dictionary for
BabyBear (docs/extractor-issues.md 9), so the hypothesis is not discharged for
it here.

## 5. The build cache

`lake exe cache get` downloads prebuilt mathlib `.olean` files, and `lake build`
does not re-check them. Re-checking the environment with `lean4checker`, or
building mathlib from source, removes this layer.

## Not trusted

- The claims in `Plonky3Lean.Claims`: they are proved.
- The Rust in `plonky3/`: it is the object being modelled.
- `.lake/`: build output.
