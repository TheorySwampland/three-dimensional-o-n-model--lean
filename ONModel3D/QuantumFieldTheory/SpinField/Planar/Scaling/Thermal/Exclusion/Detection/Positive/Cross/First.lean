module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Double

/-! A disk is tested at the first admissible plane only. Its two
scalar limits there determine every later signed measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (Resolution)
open Selection.Threshold (Fiber)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {a B : ℝ}
  {b : Board l N a} {F : b.Action} {P : Fiber}
  {C : ℝ → Frame P l} {x : Resolution P} {D : P.E →L[ℝ] P.E} {z : P.E}

structure First (C : ℝ → Frame P l) (b : Board l N a) (F : b.Action) (z : P.E) : Prop where
  norm : Tendsto (fun i => ‖vector b F i (clock N a 0 i)‖) l (𝓝 ‖z‖)
  weak : Tendsto (fun i => ⟪vector b F i (clock N a 0 i),(C (time a 0)).lift i z⟫_ℝ)
    l (𝓝 (‖z‖^2))

theorem First.strong (h : First C b F z) :
    Tendsto (fun i => dist (vector b F i (clock N a 0 i)) ((C (time a 0)).lift i z)) l (𝓝 0) :=
  (C _).strong _ h.norm h.weak

theorem First.propagate (h : First C b F (D (x.state 3))) (hn : Tendsto N l atTop) (ha : 0 < a)
    (hb : ∀ᶠ i in l, ‖b.v 0 i‖ ≤ B) (hf : ∀ᶠ i in l, ‖F i‖ ≤ 1)
    (hd : Doubles N C D) (k : ℕ) :
    Tendsto (fun i => dist (vector b F i (clock N a k i))
      ((C (time a k)).lift i (D (x.state (k+3))))) l (𝓝 0) := by
  induction k with
  | zero => exact h.strong
  | succ k ih => exact hd.advance hn ha hb hf k ih

theorem First.measurements (h : First C b F (D (x.state 3))) (hn : Tendsto N l atTop)
    (ha : 0 < a) (hb : ∀ᶠ i in l, ‖b.v 0 i‖ ≤ B) (hf : ∀ᶠ i in l, ‖F i‖ ≤ 1)
    (hc : ‖D‖ ≤ 1) (hd : Doubles N C D) : Measurements C b F x D := by
  have hs := h.propagate hn ha hb hf hd
  refine ⟨hc,fun k => ?_,fun k => ?_⟩
  · refine ((C (time a k)).norm _).congr_dist (squeeze_zero (fun _ => dist_nonneg) ?_ (hs k))
    intro i
    rw [dist_comm,Real.dist_eq,dist_eq_norm]
    exact abs_norm_sub_norm_le ..
  · rw [← real_inner_self_eq_norm_sq]
    exact inner_move ((C _).product _ _) (hs k) ((C _).norm _)

theorem first_of_measurements (h : Measurements C b F x D) :
    First C b F (D (x.state 3)) := ⟨h.norm 0,h.weak 0⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
