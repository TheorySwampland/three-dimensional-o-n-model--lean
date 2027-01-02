module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Origin
import Mathlib.Tactic.Positivity

/-! Take the analytic expansion at each actual origin. A common origin neighborhood bounds the changed coefficients before composing with the subexponential positive orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Lag
open Lag.Ordinary (Encodes Light)
open Period (Stacked Parallel)
open Resolve (Both branch pair pair_bound)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X E V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k C : ℕ}
    {D H : ℤ → Family ℕ X E} {p : Family ℕ X E}

open Meet.Trajectory (Growth Mild)
variable {o : E} {f : E → V} {a : FormalMultilinearSeries ℝ E V} [CompleteSpace V]

private theorem uniform {β : Type} [NormedAddCommGroup β]
    {Y : ℕ → ℤ → β} (h : (fun z : ℕ × ℤ => Y z.1 z.2) =O[l ×ˢ ⊤] fun _ => (1:ℝ)) :
    Meet.Trajectory.Mild l Y := by
  intro δ hδ
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  refine ⟨C,hC.le,?_⟩
  filter_upwards [(all_iff (P := fun s j => ‖Y s j‖ ≤ C * ‖(1:ℝ)‖)).mp hb.bound] with s hs j
  have he := hs j
  rw [norm_one,mul_one] at he
  exact he.trans (le_mul_of_one_le_right hC.le (Green.discount_one hδ.le j))

theorem post_growth (h : State l w v D p o) (hw : PositiveScale l w)
    (hf : HasFPowerSeriesAt f a o) :
    Meet.Trajectory.Growth l (fun s j => atTable a o (D j) s) := by
  have hd := h.paired.growth hw
  have hi : Meet.Trajectory.Growth l (fun s j => centered (D j s)) := by
    intro i
    by_cases he : i = 0
    · subst i
      simp only [centered_zero]
      exact Meet.Trajectory.Mild.const l 0
    simpa only [centered,ite_eq_right he] using hd i
  obtain ⟨_,hr⟩ := hf
  have he : Meet.Trajectory.Growth l (fun s j => a.changeOrigin (origin (D j s) - o)) :=
    fun i => uniform (Y := fun s j => a.changeOrigin (origin (D j s) - o) i)
      ((moving_expansion hr h.limit).1 i)
  exact hi.comp he

theorem post_stack (h : State l w v D p o) (hw : PositiveScale l w)
    (hf : HasFPowerSeriesAt f a o) {g : ℕ → ℤ} (hg : ∀ i, (g i).natAbs = i) :
    Stacked l (fun i => atTable a o (D (g i))) := by
  have hb : BoundedCoeff l (atTable a o p) :=
    (Evaluates.field hf h.bounded h.base hw.zero).bounded
  have ht : Tail (fun j => atTable a o (D j)) (atTable a o p) := by
    intro s
    obtain ⟨m,hm⟩ := h.tail s
    exact ⟨m,fun j hj => congrArg (substitute a o) (hm j hj)⟩
  exact stack hb ht (post_growth h hw hf) hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
