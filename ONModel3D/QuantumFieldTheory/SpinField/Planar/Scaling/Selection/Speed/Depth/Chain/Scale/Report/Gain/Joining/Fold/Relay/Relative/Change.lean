module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use one small free first moment and a bounded first moment for every remaining factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Finset MeasureTheory TreeJet TreeJet.Replace
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Thermal.Dose.Prediction (Clear)
open QFTInfra.Lattice.MaximalCorrelation (translate)
open Meet.Marker (word mix rest)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {μ : ProbabilityMeasure Ω} {H : Observable} {m : ℕ} {C D η : ℝ}
    {I : Type} [Fintype I] {z : I → Site} {l : I → ℕ} {f g : I → Observable}

structure Comparison (l : I → ℕ) (f g : I → Observable) (D η : ℝ) : Prop where
  left : Factors l f
  right : Factors l g
  first : ∀ i, prediction (f i) (l i) ≤ D
  second : ∀ i, prediction (g i) (l i) ≤ D
  delta : ∀ i, prediction (f i-g i) (l i) ≤ η

def change (f g : I → Observable) (a : Finset I) (i j : I) :=
  if j = i then f i-g i else mix a f g j

namespace Comparison

variable (h : Comparison l f g D η) (a : Finset I) (i : I)
include h

omit [Fintype I] in
theorem factors : Factors l (change f g a i) := by
  constructor
  · intro j
    unfold change mix
    split_ifs
    · exact (h.left.bounded i).sub (h.right.bounded i)
    · exact h.left.bounded j
    exact h.right.bounded j
  intro j
  by_cases hj : j = i
  · subst j
    rw [change,ite_eq_left rfl]
    exact fun _ _ he => congrArg₂ (· - ·) (h.left.supported i he) (h.right.supported i he)
  rw [change,ite_eq_right hj,mix]
  split
  · exact h.left.supported j
  exact h.right.supported j

theorem fee (hC : 0 < C) :
    ∏ j, C * prediction (change f g a i j) (l j) ≤
      (C*η) * (max 1 (C*D))^(Fintype.card I) := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have hu := le_max_left 1 (C*D)
  refine mul_le_mul ?_ ?_ (prod_nonneg fun j _ => mul_nonneg hC.le (prediction_nonneg ..))
    (mul_nonneg hC.le ((prediction_nonneg ..).trans (h.delta i)))
  · rw [change,ite_eq_left rfl]
    exact mul_le_mul_of_nonneg_left (h.delta i) hC.le
  refine (prod_le_prod₀ (g := fun _ => max 1 (C*D)) (fun j _ =>
    mul_nonneg hC.le (prediction_nonneg ..)) fun j hj => ?_).trans ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) (le_max_right ..)
    rw [change,ite_eq_right (ne_of_mem_erase hj),mix]
    split
    · exact h.first j
    exact h.second j
  rw [prod_const]
  exact pow_le_pow_right₀ hu ((card_le_card (erase_subset ..)).trans_eq card_univ)

end Comparison

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
