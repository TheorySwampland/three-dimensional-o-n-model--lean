module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Panel

/-! A sign in the marked numerator passes through the conditional prediction.
The invariant marginal needs only the degrees being read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Finset WordJet PowerSeries
open Expense (Same)
open Profile (Panel base unitSeries unit_zero)
open scoped Classical

variable {k : ℕ} {p q : Direction}

theorem inverse (h : Same k p q) (hp : coeff 0 p = 1) (hq : coeff 0 q = 1) :
    Same k p⁻¹ q⁻¹ := by
  refine Same.cancel ?_ hp
  have hp' : constantCoeff p ≠ 0 := by rw [← coeff_zero_eq_constantCoeff_apply,hp]; exact one_ne_zero
  have hq' : constantCoeff q ≠ 0 := by rw [← coeff_zero_eq_constantCoeff_apply,hq]; exact one_ne_zero
  have he := h.mul (w := q⁻¹) (z := q⁻¹) (fun _ _ => rfl)
  rw [PowerSeries.mul_inv_cancel _ hq'] at he
  rw [PowerSeries.mul_inv_cancel _ hp']
  exact fun i hi => (he i hi).symm

theorem product {I : Type} (S : Finset I) (p q : I → Direction)
    (h : ∀ i, Same k (p i) (q i)) : Same k (∏ i ∈ S, p i) (∏ i ∈ S, q i) := by
  induction S using Finset.induction_on with
  | empty => exact fun _ _ => by rw [prod_empty,prod_empty]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i).mul ih

variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T T' : Panel A} {g : T.Test → X → Direction} {g' : T'.Test → X → Direction}
    {o : T.Ω} {o' : T'.Ω} {i : T.I} {i' : T'.I} {c : ℝ}

theorem leg (hg : ∀ f, Arm.Graded (g f)) (hg' : ∀ f, Arm.Graded (g' f))
    (hd : ∀ x, Same k (g' (T'.marginal o' i') x) (g (T.marginal o i) x))
    (hr : g' (T'.pair i') = g (T.pair i))
    (hf : ∀ x, Same k (g' (T'.marked o' i') x) (C c * g (T.marked o i) x)) (x : X) :
    Same k (T'.leg g' o' i' x) (C c * T.leg g o i x) := by
  have he : base (g' (T'.marginal o' i')) = base (g (T.marginal o i)) :=
    hd 0 0 (Nat.zero_le _)
  have hu : Same k (unitSeries (g' (T'.marginal o' i')) x)
      (unitSeries (g (T.marginal o i)) x) := by
    rw [unitSeries,unitSeries,he]
    split
    · exact fun _ _ => rfl
    exact Same.mul (fun _ _ => rfl) (hd x)
  have hz (p q : X → Direction) (hp : Arm.Graded p) (hq : Arm.Graded q) :
      coeff 0 (unitSeries p x * referenceRoot (unitSeries q x)) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply,unit_zero hp,referenceRoot_unit (unit_zero hq x),one_mul]
  have hm := inverse (hu.mul (w := referenceRoot (unitSeries (g (T.pair i)) x))
    (z := referenceRoot (unitSeries (g (T.pair i)) x)) (fun _ _ => rfl))
    (hz _ _ (hg' _) (hg _)) (hz _ _ (hg _) (hg _))
  rw [Panel.leg,Panel.leg,Panel.scale,Panel.scale,hr,he,mul_left_comm (C c),mul_left_comm (C c)]
  exact hm.mul (Same.mul (fun _ _ => rfl) (hf x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
