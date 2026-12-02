module

public import Plonky3Lean.Spec.Poseidon2
public import Plonky3Lean.Lib
public import P3BabyBear

@[expose] public section

/-!
# BabyBear's Poseidon2 internal matrices

`internal_layer_mat_mul` at widths 16, 24 and 32, as extracted: generic over
`R: PrimeCharacteristicRing`. For a dictionary that computes in a field (`Spec.Poseidon2.Models`),
each is entries `1..` of `(J + Diag(V)) · s`.
-/

open Aeneas Aeneas.Std CoreModels
open p3_baby_bear
open Plonky3Lean.Spec.Poseidon2

namespace Plonky3Lean.Proofs.Poseidon2

variable {R F : Type} [Field F] {inst : p3_field.field.PrimeCharacteristicRing R}
  {toF : R → F} {good : Set R}

/-- Reading an array built from a list reads the list. -/
theorem index_usize_from {α : Type} {n : Std.Usize} (l : List α) (h : l.length = n.val)
    (i : Std.Usize) :
    (Array.from l h : Array α n).index_usize i =
      match l[i.val]? with
      | some x => .ok x
      | none => .fail .panic := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq, Array.from_val]
  cases l[i.val]? <;> rfl

/-- Borrowing an entry of an array built from a list reads the list; writing it back sets it. -/
theorem index_mut_usize_from {α : Type} {n : Std.Usize} (l : List α) (h : l.length = n.val)
    (i : Std.Usize) :
    (Array.from l h : Array α n).index_mut_usize i =
      match l[i.val]? with
      | some x => .ok (x, fun y => Array.from (l.set i.val y) (by simp [h]))
      | none => .fail .panic := by
  simp only [Array.index_mut_usize, index_usize_from]
  cases l[i.val]? with
  | none => simp
  | some x =>
    have e : (Array.from l h : Array α n).set i =
        fun y => Array.from (l.set i.val y) (by simp [h]) := by
      funext y
      exact (Array.eq_iff _ _).mpr (by simp)
    simp [e]

/-- Updating an entry of an array built from a list sets it in the list. -/
theorem update_from {α : Type} {n : Std.Usize} (l : List α) (h : l.length = n.val)
    (i : Std.Usize) (y : α) :
    (Array.from l h : Array α n).update i y =
      match l[i.val]? with
      | some _ => .ok (Array.from (l.set i.val y) (by simp [h]))
      | none => .fail .panic := by
  simp only [Array.update, Array.getElem?_Usize_eq, Array.from_val]
  cases l[i.val]? <;> rfl

/-- `internal_layer_mat_mul` at width 16: entries `1..` of `(J + Diag(V)) · s`, for the `V` of
`babyBearDiag16`, given the sum; entry `0` is not touched. -/
theorem internal_layer_mat_mul_16.spec (h : Models inst toF good)
    (state : Array R 16#usize) (sum : R) (hs : ∀ x ∈ state.val, x ∈ good) (hsum : sum ∈ good) :
    poseidon2.BabyBearInternalLayerParameters.Insts.P3_monty_31Poseidon2InternalLayerBaseParametersBabyBearParameters16.internal_layer_mat_mul
      inst state sum ⦃ out => (∀ x ∈ out.val, x ∈ good) ∧
        out.val.map toF =
          internalLinearTail (babyBearDiag16 F) (toF sum) (state.val.map toF) ⦄ := by
  have hl : state.val.length = 16 := state.property
  generalize hv : state.val = l at hl hs
  rcases l with _ |
    ⟨x0, _ |
    ⟨x1, _ |
    ⟨x2, _ |
    ⟨x3, _ |
    ⟨x4, _ |
    ⟨x5, _ |
    ⟨x6, _ |
    ⟨x7, _ |
    ⟨x8, _ |
    ⟨x9, _ |
    ⟨x10, _ |
    ⟨x11, _ |
    ⟨x12, _ |
    ⟨x13, _ |
    ⟨x14, _ |
    ⟨x15, _ | ⟨y, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hl; done)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hs
  obtain rfl : state = Array.from [
      x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15]
      (by simp) := (Array.eq_iff _ _).mpr (by simp [hv])
  have hdup := h.dup
  have hadd := h.add
  have hsub := h.sub
  have hadda := h.add_assign
  have hdbl := h.double
  have hhlv := h.halve
  have hdiv := h.div_2exp_u64
  unfold poseidon2.BabyBearInternalLayerParameters.Insts.P3_monty_31Poseidon2InternalLayerBaseParametersBabyBearParameters16.internal_layer_mat_mul
  simp [index_usize_from, index_mut_usize_from, update_from]
  step*
  refine ⟨by simp [*], ?_⟩
  simp only [Array.from_val, List.map_cons, List.map_nil, internalLinearTail, babyBearDiag16,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.cons.injEq, and_true, true_and, *]
  and_intros <;> ring

set_option maxRecDepth 4096 in
/-- `internal_layer_mat_mul` at width 24: entries `1..` of `(J + Diag(V)) · s`, for the `V` of
`babyBearDiag24`, given the sum; entry `0` is not touched.

The body is a chain of about 168 monadic binds, deeper than `simp`'s default recursion depth. -/
theorem internal_layer_mat_mul_24.spec (h : Models inst toF good)
    (state : Array R 24#usize) (sum : R) (hs : ∀ x ∈ state.val, x ∈ good) (hsum : sum ∈ good) :
    poseidon2.BabyBearInternalLayerParameters.Insts.P3_monty_31Poseidon2InternalLayerBaseParametersBabyBearParameters24.internal_layer_mat_mul
      inst state sum ⦃ out => (∀ x ∈ out.val, x ∈ good) ∧
        out.val.map toF =
          internalLinearTail (babyBearDiag24 F) (toF sum) (state.val.map toF) ⦄ := by
  have hl : state.val.length = 24 := state.property
  generalize hv : state.val = l at hl hs
  rcases l with _ |
    ⟨x0, _ |
    ⟨x1, _ |
    ⟨x2, _ |
    ⟨x3, _ |
    ⟨x4, _ |
    ⟨x5, _ |
    ⟨x6, _ |
    ⟨x7, _ |
    ⟨x8, _ |
    ⟨x9, _ |
    ⟨x10, _ |
    ⟨x11, _ |
    ⟨x12, _ |
    ⟨x13, _ |
    ⟨x14, _ |
    ⟨x15, _ |
    ⟨x16, _ |
    ⟨x17, _ |
    ⟨x18, _ |
    ⟨x19, _ |
    ⟨x20, _ |
    ⟨x21, _ |
    ⟨x22, _ |
    ⟨x23, _ | ⟨y, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hl; done)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23⟩ := hs
  obtain rfl : state = Array.from [
      x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19,
      x20, x21, x22, x23]
      (by simp) := (Array.eq_iff _ _).mpr (by simp [hv])
  have hdup := h.dup
  have hadd := h.add
  have hsub := h.sub
  have hadda := h.add_assign
  have hdbl := h.double
  have hhlv := h.halve
  have hdiv := h.div_2exp_u64
  unfold poseidon2.BabyBearInternalLayerParameters.Insts.P3_monty_31Poseidon2InternalLayerBaseParametersBabyBearParameters24.internal_layer_mat_mul
  simp [index_usize_from, index_mut_usize_from, update_from]
  step*
  refine ⟨by simp [*], ?_⟩
  simp only [Array.from_val, List.map_cons, List.map_nil, internalLinearTail, babyBearDiag24,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.cons.injEq, and_true, true_and, *]
  and_intros <;> ring

set_option maxRecDepth 4096 in
/-- `internal_layer_mat_mul` at width 32: entries `1..` of `(J + Diag(V)) · s`, for the `V` of
`babyBearDiag32`, given the sum; entry `0` is not touched.

The body is a chain of about 224 monadic binds, deeper than `simp`'s default recursion depth. -/
theorem internal_layer_mat_mul_32.spec (h : Models inst toF good)
    (state : Array R 32#usize) (sum : R) (hs : ∀ x ∈ state.val, x ∈ good) (hsum : sum ∈ good) :
    poseidon2.BabyBearInternalLayerParameters.Insts.P3_monty_31Poseidon2InternalLayerBaseParametersBabyBearParameters32.internal_layer_mat_mul
      inst state sum ⦃ out => (∀ x ∈ out.val, x ∈ good) ∧
        out.val.map toF =
          internalLinearTail (babyBearDiag32 F) (toF sum) (state.val.map toF) ⦄ := by
  have hl : state.val.length = 32 := state.property
  generalize hv : state.val = l at hl hs
  rcases l with _ |
    ⟨x0, _ |
    ⟨x1, _ |
    ⟨x2, _ |
    ⟨x3, _ |
    ⟨x4, _ |
    ⟨x5, _ |
    ⟨x6, _ |
    ⟨x7, _ |
    ⟨x8, _ |
    ⟨x9, _ |
    ⟨x10, _ |
    ⟨x11, _ |
    ⟨x12, _ |
    ⟨x13, _ |
    ⟨x14, _ |
    ⟨x15, _ |
    ⟨x16, _ |
    ⟨x17, _ |
    ⟨x18, _ |
    ⟨x19, _ |
    ⟨x20, _ |
    ⟨x21, _ |
    ⟨x22, _ |
    ⟨x23, _ |
    ⟨x24, _ |
    ⟨x25, _ |
    ⟨x26, _ |
    ⟨x27, _ |
    ⟨x28, _ |
    ⟨x29, _ |
    ⟨x30, _ |
    ⟨x31, _ | ⟨y, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hl; done)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := hs
  obtain rfl : state = Array.from [
      x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19,
      x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31]
      (by simp) := (Array.eq_iff _ _).mpr (by simp [hv])
  have hdup := h.dup
  have hadd := h.add
  have hsub := h.sub
  have hadda := h.add_assign
  have hdbl := h.double
  have hhlv := h.halve
  have hdiv := h.div_2exp_u64
  unfold poseidon2.BabyBearInternalLayerParameters.Insts.P3_monty_31Poseidon2InternalLayerBaseParametersBabyBearParameters32.internal_layer_mat_mul
  simp [index_usize_from, index_mut_usize_from, update_from]
  step*
  refine ⟨by simp [*], ?_⟩
  simp only [Array.from_val, List.map_cons, List.map_nil, internalLinearTail, babyBearDiag32,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.cons.injEq, and_true, true_and, *]
  and_intros <;> ring

end Plonky3Lean.Proofs.Poseidon2
