module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Variation
import Mathlib.Tactic.Ring

/-! Distinguish a single varied factor in a finite product. Only that factor carries the cost of the direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Finset WordJet
open scoped Classical

variable {I : Type} [DecidableEq I] {s : Finset I} {j : I}
    {R : Type*} [CommRing R] {N : RingSeminorm R} {E δ : ℝ}

theorem pivot (hj : j ∈ s) (v : R) (u : I → R) :
    (∏ i ∈ s, if i = j then v else u i) = v * ∏ i ∈ s.erase j, u i := by
  rw [← mul_prod_erase s (fun i => if i = j then v else u i) hj,ite_eq_left rfl]
  exact congrArg (v * ·) (prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1)

theorem expense (hj : j ∈ s) (E : ℝ) (w : I → ℝ) :
    (∏ i ∈ s, 2 * (if i = j then E * w j else w i)) = E * ∏ i ∈ s, 2 * w i := by
  have eq : (∏ i ∈ s, 2 * (if i = j then E * w j else w i)) =
      ∏ i ∈ s, if i = j then 2 * (E * w j) else 2 * w i := by
    exact prod_congr rfl fun i _ => by split <;> rfl
  rw [eq,pivot hj _ (fun i => 2 * w i),← mul_prod_erase s (fun i => 2 * w i) hj]
  ring

theorem pivot_change (hj : j ∈ s) (p q : I → R) (v v' : R) (w : I → ℝ)
    (hN : N 1 ≤ 1) (hd : 0 ≤ δ)
    (h : ∀ i ∈ s, N (p i) ≤ w i ∧ N (q i) ≤ w i ∧ N (p i - q i) ≤ δ * w i)
    (hv : N v ≤ E * w j ∧ N v' ≤ E * w j ∧ N (v - v') ≤ δ * (E * w j)) :
    N (v * (∏ i ∈ s.erase j, p i) - v' * ∏ i ∈ s.erase j, q i) ≤
      δ * E * ∏ i ∈ s, 2 * w i := by
  rw [← pivot hj v p,← pivot hj v' q,mul_assoc,← expense hj]
  apply Cut.change hN hd
  intro i hi
  by_cases he : i = j
  · simp only [ite_eq_left he]
    exact hv
  simp only [ite_eq_right he]
  exact h i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end
