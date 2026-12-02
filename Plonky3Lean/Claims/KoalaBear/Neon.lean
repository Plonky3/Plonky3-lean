module

public import Plonky3Lean.Proofs.Field.KoalaBear.Neon

@[expose] public section

/-!
# KoalaBear on AArch64 with NEON: claims

What this repository asserts about `PackedKoalaBearNeon`, p3-monty-31's
`PackedMontyField31Neon<KoalaBearParameters>`, at the Plonky3 commit pinned in `plonky3/`.
The model is the aarch64-neon variants of p3-monty-31 (`crates/monty-31/variants/aarch64-neon`,
namespace `p3_monty_31_neon`) and p3-koala-bear (`crates/koala-bear/variants/aarch64-neon`,
`p3_koala_bear_neon`), extracted against the intrinsic models of `arch/` (`P3ArchShims`), with
`confuse_compiler` the identity (pre-patch `monty-31/030`). `toVector`, `lane`,
`FromVectorSafe` and the dictionary names are `Plonky3Lean.Spec.Packed.Neon`'s; `Canonical`,
`toField` and the scalar dictionaries `MontyParams` and `FieldParams` are
`Plonky3Lean.Spec.KoalaBear`'s, so a lane is read exactly as a scalar `KoalaBear` is, and
`KoalaBear.Field` is CompPoly's specification of the field.

For packed inputs whose lanes are canonical, `Add`, `Sub`, `Mul` and `Neg`:

* never fail, and end in a call `from_vector(v)` whose `v` has canonical lanes, which is the
  safety condition `from_vector` documents (`*.from_vector_arg`);
* give a result whose lanes are canonical, lane `i` being what the portable scalar operator
  returns on lane `i` of the inputs (`*.lanewise`);
* and so, by the scalar claims, stand lane by lane for the field operation (`*.toField`).

`Mul` is NEON's signed Montgomery multiplication (`vqdmulhq_s32`); its arithmetic is proved for
any valid parameters in `Plonky3Lean.Proofs.Neon.monty_signed`.

`PackedMontyField31Neon::halve` is not in the model; `halve_neon`, the vector it passes to
`from_vector`, is, and is claimed on the lanes of a `uint32x4_t`.

Not claimed: the impls whose right operand is a scalar `MontyField31` (they `broadcast` it
first), the assigning operators, `halve` itself and the rest of `PrimeCharacteristicRing` and
`PackedField` (`cube`, `exp_const`, `dot_product`, interleaving, the packed Poseidon layers),
the intrinsic models themselves (trusted, and tested against the hardware in `arch/tests/`),
`confuse_compiler`'s stand-in, and the `transmute` layout assumptions `to_vector`,
`to_signed_vector` and `from_vector` rest on (`STATUS.md`).
-/

open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.Packed.Neon
open Plonky3Lean.Spec.KoalaBear (MontyParams FieldParams Canonical toField)
open p3_monty_31_neon.aarch64_neon.packing.PackedMontyField31Neon.Insts

namespace Plonky3Lean.Claims.P3KoalaBear

/-! ## KoalaBear's NEON parameters

The koala-bear variant re-extracts `KoalaBearParameters`' `MontyParameters` dictionary into the
monty-31 variant's record; read as P3Monty31's record it is the scalar `MontyParams`. Its
`MontyParametersNeon` constants hold `PRIME` and `MONTY_MU` in every lane. -/

/-- The bridge: the NEON build's `MontyParameters` dictionary for `KoalaBearParameters` is the
scalar one, member for member. -/
theorem aarch64_neon.KoalaBearParameters.MontyParameters.toPortable :
    toPortable KoalaBearMontyParamsNeon = MontyParams :=
  Proofs.P3KoalaBear.Neon.KoalaBearMontyParamsNeon.toPortable

/-- `PACKED_P` is `PRIME = 2130706433` in every lane, `PACKED_MU` is `MONTY_MU = 2164260865` in
every lane read as a `u32`, and KoalaBear's `MontyParameters` are valid. -/
theorem aarch64_neon.KoalaBearParameters.valid :
    Valid KoalaBearPackedParams 2130706433#u32 2164260865#u32 :=
  Proofs.P3KoalaBear.Neon.packedValid

/-! ## Lane `i` is the scalar operator on lane `i` -/

/-- Packed `x + y` on canonical lanes has canonical lanes, lane `i` being the scalar
`x[i] + y[i]`. -/
theorem aarch64_neon.PackedKoalaBearNeon.add.lanewise (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithAddPackedMontyField31NeonPackedMontyField31Neon.add KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 4, Canonical (toVector z)[i]) ∧ ∀ i : Fin 4,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithAddMontyField31MontyField31.add
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ :=
  Proofs.P3KoalaBear.Neon.add.lanewise x y hx hy

/-- Packed `x - y` on canonical lanes has canonical lanes, lane `i` being the scalar
`x[i] - y[i]`. -/
theorem aarch64_neon.PackedKoalaBearNeon.sub.lanewise (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithSubPackedMontyField31NeonPackedMontyField31Neon.sub KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 4, Canonical (toVector z)[i]) ∧ ∀ i : Fin 4,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithSubMontyField31MontyField31.sub
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ :=
  Proofs.P3KoalaBear.Neon.sub.lanewise x y hx hy

/-- Packed `x * y` on canonical lanes has canonical lanes, lane `i` being the scalar
`x[i] * y[i]`: the vector Montgomery multiplication, with its signed intermediate, agrees with
the scalar one. -/
theorem aarch64_neon.PackedKoalaBearNeon.mul.lanewise (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithMulPackedMontyField31NeonPackedMontyField31Neon.mul KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 4, Canonical (toVector z)[i]) ∧ ∀ i : Fin 4,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithMulMontyField31MontyField31.mul
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ :=
  Proofs.P3KoalaBear.Neon.mul.lanewise x y hx hy

/-- Packed `-x` on canonical lanes has canonical lanes, lane `i` being the scalar `-x[i]`. -/
theorem aarch64_neon.PackedKoalaBearNeon.neg.lanewise (x : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) :
    CoreOpsArithNegPackedMontyField31Neon.neg KoalaBearPackedParams x
      ⦃ z => (∀ i : Fin 4, Canonical (toVector z)[i]) ∧ ∀ i : Fin 4,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithNegMontyField31.neg
          FieldParams (toVector x)[i] = .ok (toVector z)[i] ⦄ :=
  Proofs.P3KoalaBear.Neon.neg.lanewise x hx

/-- `halve_neon(v)`, which `PackedKoalaBearNeon::halve` passes to `from_vector`, on a vector with
canonical lanes: its lanes are canonical, and lane `i` is the scalar `halve` of lane `i`. -/
theorem aarch64_neon.halve_neon.lanewise (v : U32x4) (hv : FromVectorSafe KoalaBear.fieldSize v) :
    p3_monty_31_neon.aarch64_neon.utils.halve_neon KoalaBearPackedParams v
      ⦃ r => FromVectorSafe KoalaBear.fieldSize r ∧ ∀ i : Fin 4,
        p3_monty_31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.halve
          FieldParams ⟨lane v i, ()⟩ = .ok ⟨lane r i, ()⟩ ⦄ :=
  Proofs.P3KoalaBear.Neon.halve_neon.lanewise v hv

/-! ## As field elements -/

/-- Packed `x + y` is lane-wise addition in `KoalaBear.Field`. -/
theorem aarch64_neon.PackedKoalaBearNeon.add.toField (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithAddPackedMontyField31NeonPackedMontyField31Neon.add KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 4, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] + toField (toVector y)[i] ⦄ :=
  Proofs.P3KoalaBear.Neon.add.toField x y hx hy

/-- Packed `x - y` is lane-wise subtraction in `KoalaBear.Field`. -/
theorem aarch64_neon.PackedKoalaBearNeon.sub.toField (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithSubPackedMontyField31NeonPackedMontyField31Neon.sub KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 4, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] - toField (toVector y)[i] ⦄ :=
  Proofs.P3KoalaBear.Neon.sub.toField x y hx hy

/-- Packed `x * y` is lane-wise multiplication in `KoalaBear.Field`. -/
theorem aarch64_neon.PackedKoalaBearNeon.mul.toField (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithMulPackedMontyField31NeonPackedMontyField31Neon.mul KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 4, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] * toField (toVector y)[i] ⦄ :=
  Proofs.P3KoalaBear.Neon.mul.toField x y hx hy

/-- Packed `-x` is lane-wise negation in `KoalaBear.Field`. -/
theorem aarch64_neon.PackedKoalaBearNeon.neg.toField (x : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) :
    CoreOpsArithNegPackedMontyField31Neon.neg KoalaBearPackedParams x
      ⦃ z => ∀ i : Fin 4, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = -toField (toVector x)[i] ⦄ :=
  Proofs.P3KoalaBear.Neon.neg.toField x hx

/-- `halve_neon(v)` is lane-wise halving in `KoalaBear.Field`. -/
theorem aarch64_neon.halve_neon.toField (v : U32x4) (hv : FromVectorSafe KoalaBear.fieldSize v) :
    p3_monty_31_neon.aarch64_neon.utils.halve_neon KoalaBearPackedParams v
      ⦃ r => FromVectorSafe KoalaBear.fieldSize r ∧ ∀ i : Fin 4,
        toField ⟨lane r i, ()⟩ * 2 = toField ⟨lane v i, ()⟩ ⦄ :=
  Proofs.P3KoalaBear.Neon.halve_neon.toField v hv

/-! ## `from_vector`'s safety condition

`from_vector` is `unsafe`: "each element of vector must be in `0..P`". Each operator's last
call is `from_vector(v)`; on canonical inputs that `v` meets the condition. (`from_vector`
transmutes, so the vector is determined by the result.) For `halve`, the vector is
`halve_neon`'s result, which `aarch64_neon.halve_neon.lanewise` covers. -/

theorem aarch64_neon.PackedKoalaBearNeon.add.from_vector_arg (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithAddPackedMontyField31NeonPackedMontyField31Neon.add KoalaBearPackedParams x y =
        p3_monty_31_neon.aarch64_neon.packing.PackedMontyField31Neon.from_vector
          KoalaBearPackedParams v :=
  Proofs.P3KoalaBear.Neon.add.from_vector_arg x y hx hy

theorem aarch64_neon.PackedKoalaBearNeon.sub.from_vector_arg (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithSubPackedMontyField31NeonPackedMontyField31Neon.sub KoalaBearPackedParams x y =
        p3_monty_31_neon.aarch64_neon.packing.PackedMontyField31Neon.from_vector
          KoalaBearPackedParams v :=
  Proofs.P3KoalaBear.Neon.sub.from_vector_arg x y hx hy

theorem aarch64_neon.PackedKoalaBearNeon.mul.from_vector_arg (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithMulPackedMontyField31NeonPackedMontyField31Neon.mul KoalaBearPackedParams x y =
        p3_monty_31_neon.aarch64_neon.packing.PackedMontyField31Neon.from_vector
          KoalaBearPackedParams v :=
  Proofs.P3KoalaBear.Neon.mul.from_vector_arg x y hx hy

theorem aarch64_neon.PackedKoalaBearNeon.neg.from_vector_arg (x : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithNegPackedMontyField31Neon.neg KoalaBearPackedParams x =
        p3_monty_31_neon.aarch64_neon.packing.PackedMontyField31Neon.from_vector
          KoalaBearPackedParams v :=
  Proofs.P3KoalaBear.Neon.neg.from_vector_arg x hx

end Plonky3Lean.Claims.P3KoalaBear
