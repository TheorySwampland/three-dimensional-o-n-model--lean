module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Expansion
import Mathlib.Tactic.Positivity

/-! In a complex attachment history, any term lost at the cutoff pays at least one late-layer charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open Filter
open scoped Classical Topology

open Finset hiding expect

variable {I : Type} {y : ℝ} (H : Finset I) (w : I → ℂ)

def stamp (H : Finset I) (y : ℝ) (w : I → ℂ) (i : I) : ℝ :=
  (if i ∈ H then 1 else y) * ‖w i‖

theorem stamp_dominates (hy : 1 ≤ y) (i : I) : ‖w i‖ ≤ stamp H y w i := by
  apply le_mul_of_one_le_left (norm_nonneg _)
  split
  · exact le_rfl
  exact hy

theorem stamp_nonneg (hy : 1 ≤ y) (i : I) : 0 ≤ stamp H y w i :=
  (norm_nonneg _).trans (stamp_dominates H w hy i)

theorem stamp_prod (hy : 1 ≤ y) (V : Finset I) :
    ‖∏ i ∈ V, w i‖ ≤ ∏ i ∈ V, stamp H y w i := by
  rw [norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => stamp_dominates H w hy i

theorem stamp_extra (hy : 1 ≤ y) (V : Finset I) (hv : ¬ V ⊆ H) :
    y * ‖∏ i ∈ V, w i‖ ≤ ∏ i ∈ V, stamp H y w i := by
  obtain ⟨i,hi,hx⟩ := not_subset.mp hv
  simp only [norm_prod,stamp,prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => norm_nonneg _)
  rw [← mul_prod_erase V _ hi,ite_eq_right hx]
  refine le_mul_of_one_le_right (zero_le_one.trans hy) (one_le_prod₀ ?_)
  intro j _
  split
  · exact le_rfl
  exact hy

def saved (H V : Finset I) (x : ℂ) : ℂ := if V ⊆ H then x else 0

def costAt (H V : Finset I) (y : ℝ) (x z : ℂ) := if V ⊆ H then y * ‖x-z‖ else ‖x‖

theorem stamp_error (hy : 1 ≤ y) (V : Finset I) (x z : ℂ) :
    y * ‖(∏ i ∈ V, w i)*x - (∏ i ∈ V, w i)*saved H V z‖ ≤
      (∏ i ∈ V, stamp H y w i) * |costAt H V y x z| := by
  have hp : 0 ≤ y := zero_le_one.trans hy
  rw [← mul_sub,norm_mul]
  by_cases hv : V ⊆ H
  · rw [costAt,saved,ite_eq_left hv,ite_eq_left hv,abs_of_nonneg (by positivity : 0 ≤ y * ‖x-z‖),
      mul_left_comm]
    exact mul_le_mul_of_nonneg_right (stamp_prod H w hy _) (by positivity)
  rw [costAt,saved,ite_eq_right hv,ite_eq_right hv,abs_norm,sub_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (stamp_extra H w hy V hv) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
