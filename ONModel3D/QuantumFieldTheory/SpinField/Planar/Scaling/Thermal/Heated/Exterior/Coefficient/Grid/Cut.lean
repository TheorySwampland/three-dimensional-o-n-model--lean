module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Clipping an integrand before the spatial sum

A tail bound at one height suffices at every larger height. The mass
of the excess controls the distance from the clipped sum, including
for signed insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid

open Critical MeasureTheory QFTInfra.Foundation Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Dose.Forest
open scoped Topology
variable {M n k : ℕ} {X : Config 2 k} {u v : ℕ → ℕ}

def cut (L x : ℝ) := min L (max (-L) x)

theorem cut_bound {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |cut L x| ≤ L :=
  abs_le.mpr ⟨le_min (neg_le_self hL) (le_max_left _ _),min_le_left _ _⟩

theorem cut_error {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    |x - cut L x| = max 0 (|x| - L) := by
  unfold cut
  rcases le_total x (-L) with h|h
  · rw [max_eq_left h,min_eq_right (neg_le_self hL),abs_of_nonpos (h.trans (neg_nonpos.mpr hL)),
      abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (by linarith only [h])]
    linarith
  rw [max_eq_right h]
  rcases le_total x L with h'|h'
  · rw [min_eq_right h',sub_self,abs_zero,max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨h,h'⟩))]
  rw [min_eq_left h',abs_of_nonneg (hL.trans h'),abs_of_nonneg (sub_nonneg.mpr h'),
    max_eq_right (sub_nonneg.mpr h')]

theorem cut_cost {R : ℕ} {L H : ℝ} (hH : 0 ≤ H) (hl : L ≤ H)
    (F : (Fin n → LatticeBond) → ℝ) :
    dist (mass M R F) (mass M R (cut H ∘ F)) ≤
      mass M R (fun x => max 0 (|F x|-L)) := by
  rw [Real.dist_eq,mass,mass,mass,← sub_div,abs_div,
    abs_of_nonneg (by positivity : 0 ≤ ((R:ℝ)^3)^Fintype.card (Fin n)),← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Function.comp_apply,cut_error hH]
  exact max_le_max le_rfl (sub_le_sub_left hl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid
end
