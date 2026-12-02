module

public import Plonky3Lean.Proofs.Field.Neon.ToField
public import Plonky3Lean.Proofs.Field.KoalaBear.Packed

@[expose] public section

/-!
# KoalaBear: the NEON packed arithmetic, at KoalaBear's parameters

The generic results of `Plonky3Lean.Proofs.Neon`, at the dictionaries the koala-bear variant
(`P3KoalaBearNeon`) extracts for `KoalaBearParameters`: the variant's `MontyParameters`
dictionary is P3KoalaBear's `MontyParams` (`KoalaBearMontyParamsNeon.toPortable`, the bridge),
and `PACKED_P` and `PACKED_MU` hold `PRIME` and `MONTY_MU` in every lane (`packedValid`).

Lane `i` of each packed result is the portable scalar operator on lane `i` of the inputs, and so
stands for the field operation on lane `i`, in CompPoly's `KoalaBear.Field`.
-/

open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Lib Plonky3Lean.Spec.Packed.Neon
open Plonky3Lean.Spec.KoalaBear (MontyParams FieldParams Element Canonical toField)

namespace Plonky3Lean.Proofs.P3KoalaBear.Neon

/-- The bridge: the variant's `MontyParameters` dictionary for `KoalaBearParameters`, read as
P3Monty31's record, is P3KoalaBear's `MontyParams`. The constants are bound to P3KoalaBear's,
the derived impls are P3KoalaBear's, and `MONTY_MASK` is the trait default in both. -/
theorem KoalaBearMontyParamsNeon.toPortable : toPortable KoalaBearMontyParamsNeon = MontyParams := by
  unfold Spec.Packed.Neon.toPortable KoalaBearMontyParamsNeon MontyParams
  rw [p3_koala_bear_neon.koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters,
    p3_koala_bear.koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters]
  rfl

theorem lanes_of_repeat (x : Std.U32) (d : U32x4) (hdx : ∀ y ∈ d.val, y = x) (i : Fin 4) :
    lane d i = x := by
  have hi : i.val < d.val.length := by rw [Neon.A.len]; exact i.isLt
  simp only [lane, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hdx _ (List.getElem_mem hi)

/-- KoalaBear's NEON parameters are valid: `PACKED_P` is `PRIME` in every lane, and `PACKED_MU`
is `MONTY_MU` in every lane, read as a `u32` (the `i32` `-0x7effffff`). -/
theorem packedValid : Valid KoalaBearPackedParams 2130706433#u32 2164260865#u32 where
  monty := by
    show Spec.Monty31.Valid (toPortable KoalaBearMontyParamsNeon) _ _
    rw [KoalaBearMontyParamsNeon.toPortable]; exact Packed.valid
  packed_p := by
    obtain ⟨d, hd, hdx⟩ := array_repeat_eq 4#usize core.U32.Insts.CoreCloneClone (fun _ => rfl)
      2130706433#u32
    refine ⟨d, ?_, lanes_of_repeat _ d hdx⟩
    show p3_koala_bear_neon.koala_bear.KoalaBearParameters.Insts.P3_monty_31Aarch64_neonPackingMontyParametersNeon.PACKED_P = _
    unfold p3_koala_bear_neon.koala_bear.KoalaBearParameters.Insts.P3_monty_31Aarch64_neonPackingMontyParametersNeon.PACKED_P
    rw [hd, bind_ok]; rfl
  packed_mu := by
    obtain ⟨d, hd, hdx⟩ := array_repeat_eq 4#usize core.I32.Insts.CoreCloneClone (fun _ => rfl)
      (-2130706431)#i32
    refine ⟨d, ?_, fun i => ?_⟩
    · show p3_koala_bear_neon.koala_bear.KoalaBearParameters.Insts.P3_monty_31Aarch64_neonPackingMontyParametersNeon.PACKED_MU = _
      unfold p3_koala_bear_neon.koala_bear.KoalaBearParameters.Insts.P3_monty_31Aarch64_neonPackingMontyParametersNeon.PACKED_MU
      rw [hd, bind_ok]; rfl
    · have hi : i.val < d.val.length := by rw [Neon.A.len]; exact i.isLt
      have hx : slane d i = (-2130706431)#i32 := by
        simp only [slane, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some]
        exact hdx _ (List.getElem_mem hi)
      rw [hx]
      rfl

/-! ## Lane `i` is the scalar operator on lane `i` -/

open p3_monty_31_neon.aarch64_neon.packing.PackedMontyField31Neon.Insts

theorem add.lanewise (x y : PackedKoalaBearNeon) (hx : ∀ i : Fin 4, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithAddPackedMontyField31NeonPackedMontyField31Neon.add KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 4, Canonical (toVector z)[i]) ∧ ∀ i : Fin 4,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithAddMontyField31MontyField31.add
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ := by
  have h := _root_.Plonky3Lean.Proofs.Neon.add.lanewise packedValid x y hx hy
  rw [KoalaBearMontyParamsNeon.toPortable] at h
  exact h

theorem sub.lanewise (x y : PackedKoalaBearNeon) (hx : ∀ i : Fin 4, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithSubPackedMontyField31NeonPackedMontyField31Neon.sub KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 4, Canonical (toVector z)[i]) ∧ ∀ i : Fin 4,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithSubMontyField31MontyField31.sub
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ := by
  have h := _root_.Plonky3Lean.Proofs.Neon.sub.lanewise packedValid x y hx hy
  rw [KoalaBearMontyParamsNeon.toPortable] at h
  exact h

theorem mul.lanewise (x y : PackedKoalaBearNeon) (hx : ∀ i : Fin 4, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithMulPackedMontyField31NeonPackedMontyField31Neon.mul KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 4, Canonical (toVector z)[i]) ∧ ∀ i : Fin 4,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithMulMontyField31MontyField31.mul
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ := by
  have h := _root_.Plonky3Lean.Proofs.Neon.mul.lanewise packedValid x y hx hy
  rw [KoalaBearMontyParamsNeon.toPortable] at h
  exact h

theorem neg.lanewise (x : PackedKoalaBearNeon) (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) :
    CoreOpsArithNegPackedMontyField31Neon.neg KoalaBearPackedParams x
      ⦃ z => (∀ i : Fin 4, Canonical (toVector z)[i]) ∧ ∀ i : Fin 4,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithNegMontyField31.neg
          FieldParams (toVector x)[i] = .ok (toVector z)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Neon.neg.lanewise packedValid FieldParams Packed.fieldValid Packed.monty_zero x hx

/-- `halve_neon(v)`, the vector `PackedMontyField31Neon::halve` passes to `from_vector`, for `v`
with canonical lanes: its lanes are canonical, and lane `i` is the scalar `halve` of lane `i`. -/
theorem halve_neon.lanewise (v : U32x4) (hv : FromVectorSafe KoalaBear.fieldSize v) :
    p3_monty_31_neon.aarch64_neon.utils.halve_neon KoalaBearPackedParams v
      ⦃ r => FromVectorSafe KoalaBear.fieldSize r ∧ ∀ i : Fin 4,
        p3_monty_31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.halve
          FieldParams ⟨lane v i, ()⟩ = .ok ⟨lane r i, ()⟩ ⦄ :=
  _root_.Plonky3Lean.Proofs.Neon.halve_neon.lanewise packedValid FieldParams Packed.fieldValid v hv

/-! ## As field elements -/

theorem add.toField (x y : PackedKoalaBearNeon) (hx : ∀ i : Fin 4, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithAddPackedMontyField31NeonPackedMontyField31Neon.add KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 4, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] + toField (toVector y)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Neon.add.toField packedValid Packed.prime_val x y hx hy

theorem sub.toField (x y : PackedKoalaBearNeon) (hx : ∀ i : Fin 4, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithSubPackedMontyField31NeonPackedMontyField31Neon.sub KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 4, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] - toField (toVector y)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Neon.sub.toField packedValid Packed.prime_val x y hx hy

theorem mul.toField (x y : PackedKoalaBearNeon) (hx : ∀ i : Fin 4, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    CoreOpsArithMulPackedMontyField31NeonPackedMontyField31Neon.mul KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 4, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] * toField (toVector y)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Neon.mul.toField packedValid Packed.prime_val x y hx hy

theorem neg.toField (x : PackedKoalaBearNeon) (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) :
    CoreOpsArithNegPackedMontyField31Neon.neg KoalaBearPackedParams x
      ⦃ z => ∀ i : Fin 4, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = -toField (toVector x)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Neon.neg.toField packedValid Packed.prime_val FieldParams Packed.fieldValid Packed.monty_zero x hx

theorem halve_neon.toField (v : U32x4) (hv : FromVectorSafe KoalaBear.fieldSize v) :
    p3_monty_31_neon.aarch64_neon.utils.halve_neon KoalaBearPackedParams v
      ⦃ r => FromVectorSafe KoalaBear.fieldSize r ∧ ∀ i : Fin 4,
        toField ⟨lane r i, ()⟩ * 2 = toField ⟨lane v i, ()⟩ ⦄ :=
  _root_.Plonky3Lean.Proofs.Neon.halve_neon.toField packedValid Packed.prime_val FieldParams Packed.fieldValid v hv

/-! ## `from_vector`'s safety condition -/

theorem add.from_vector_arg (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithAddPackedMontyField31NeonPackedMontyField31Neon.add KoalaBearPackedParams x y =
        p3_monty_31_neon.aarch64_neon.packing.PackedMontyField31Neon.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Neon.add.from_vector_arg packedValid x y hx hy
  ⟨v, hs, he⟩

theorem sub.from_vector_arg (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithSubPackedMontyField31NeonPackedMontyField31Neon.sub KoalaBearPackedParams x y =
        p3_monty_31_neon.aarch64_neon.packing.PackedMontyField31Neon.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Neon.sub.from_vector_arg packedValid x y hx hy
  ⟨v, hs, he⟩

theorem mul.from_vector_arg (x y : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 4, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithMulPackedMontyField31NeonPackedMontyField31Neon.mul KoalaBearPackedParams x y =
        p3_monty_31_neon.aarch64_neon.packing.PackedMontyField31Neon.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Neon.mul.from_vector_arg packedValid x y hx hy
  ⟨v, hs, he⟩

theorem neg.from_vector_arg (x : PackedKoalaBearNeon)
    (hx : ∀ i : Fin 4, Canonical (toVector x)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithNegPackedMontyField31Neon.neg KoalaBearPackedParams x =
        p3_monty_31_neon.aarch64_neon.packing.PackedMontyField31Neon.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Neon.neg.from_vector_arg packedValid x hx
  ⟨v, hs, he⟩

end Plonky3Lean.Proofs.P3KoalaBear.Neon
