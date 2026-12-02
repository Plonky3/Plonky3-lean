module

public import Plonky3Lean.Proofs.Field.BabyBear.Generic
public import Plonky3Lean.Proofs.Field.Monty31.DotProduct

@[expose] public section

/-!
# BabyBear: `sum_array` and `dot_product`

The generic results of `Monty31/Sum.lean` and `Monty31/DotProduct.lean`, at BabyBear's parameters
and read through `Plonky3Lean.Spec.BabyBear.toField`.

BabyBear's prime is above `2^30`, which the arm of `dot_product` for `N >= 9` needs.
-/

open Aeneas Aeneas.Std CoreModels
open p3_baby_bear
open Plonky3Lean.Spec.BabyBear

namespace Plonky3Lean.Proofs.P3BabyBear

/-- `BabyBear::sum_array::<N>` on `N <= 2^33` canonical elements is canonical, and is the sum of
the field elements they stand for. -/
theorem baby_bear.BabyBear.sum_array.toField (N : Std.Usize) (input : Slice Element)
    (hN : N.val = input.val.length) (hc : ∀ x ∈ input.val, Canonical x) (h33 : N.val ≤ 2 ^ 33) :
    p3_monty_31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.sum_array N
      FieldParams input
      ⦃ c => Canonical c ∧ Spec.BabyBear.toField c = (input.val.map Spec.BabyBear.toField).sum ⦄ :=
  Proofs.Monty31.monty_31.MontyField31.sum_array.toField fieldValid rfl
    FieldParams.MONTY_ZERO.toField N input hN hc h33

/-- `BabyBear::dot_product::<N>` on two arrays of `N <= 2^34` canonical elements is canonical, and
is the dot product of the field elements they stand for. -/
theorem baby_bear.BabyBear.dot_product.toField {N : Std.Usize} (lhs rhs : Array Element N)
    (hl : ∀ x ∈ lhs.val, Canonical x) (hr : ∀ x ∈ rhs.val, Canonical x) (hN : N.val ≤ 2 ^ 34) :
    p3_monty_31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product
      FieldParams lhs rhs
      ⦃ c => Canonical c ∧ Spec.BabyBear.toField c =
        (List.zipWith (fun a b => Spec.BabyBear.toField a * Spec.BabyBear.toField b)
          lhs.val rhs.val).sum ⦄ := by
  refine WP.spec_mono (Proofs.Monty31.monty_31.MontyField31.dot_product.toField fieldValid rfl
    (by decide) FieldParams.MONTY_ZERO.toField lhs rhs hl hr hN) fun c hc => ⟨hc.1, ?_⟩
  have h := hc.2
  rw [Proofs.Monty31.dotField_eq_zipWith _ _ _ _ lhs.property rhs.property] at h
  exact h

end Plonky3Lean.Proofs.P3BabyBear
