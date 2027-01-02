module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Swing.Column
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the reference swing and the unchanged word before choosing the terminal horizon multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured

open Filter Finset Asymptotics Meet Network
open Network.Flow (Frame Tuning Wide Sphere pad)
open Network.Flow.Mark (Space Book)
open Selection.Path Selection.Path.Series
open Move Secant PowerSeries WordJet
open Meet.Resolvent (Sequence)
open Real (log exp)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {A B C₀ C W : ℝ} {v : Flow.Family} {g : Sphere} {k j n T M : ℕ}

variable [Fintype κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {p : Family ℕ X (Table.Map F.Tone)}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

theorem swing_reference (o : F.Tables) (u : Wide) (hf : Flow.Fit F)
    (ha : Flow.Room.Ample F N F.bound)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => Meet.Trajectory.layer (R s)))
    (hp' : BoundedCoeff l p) (k : ℕ) (hC : 1 ≤ C₀) :
    ∃ C ≥ (1:ℝ), ∀ B ≥ (1:ℝ), ∀ᶠ s in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 →
      ∀ T : ℕ, (T:ℝ) ≤ B*window w s → ∀ v g,
        F.diagram.size (pad v g) ≤ C₀*window w s → Time.extent F (v,g) ≤ C₀*window w s →
        let f := Read.word o u R p s n x 0
        Falls k T (C*window w s) (log 2) (fun j i =>
          ∑ d, F.ends.left i d • (f (Flow.join v (F.crown d ((v,g),j))) -
            f v * f (F.crown d ((v,g),j)))) ∧
        testNorm k 1 (f v) ≤ exp (C*window w s) := by
  refine ⟨Swing.allowance F C₀,Swing.allowance_one F hC,?_⟩
  intro B _
  filter_upwards [hw.large,uniform o u hw hJ hR hp' k (Swing.span F B C₀) one_pos]
    with s hs hu n hn x hx T hT v g hv hh f
  have h : Swing.Readable F u k (window w s) B C₀ f := by
    have hz : |((0:ℤ):ℝ)| ≤ Swing.span F B C₀*window w s := by
      rw [Int.cast_zero,abs_zero]
      exact mul_nonneg (Swing.span_pos F B hC) (zero_le_one.trans hs)
    intro z hz'
    simpa only [one_mul] using hu n hn x hx 0 hz z hz'
  exact Swing.falls h hf ha hC hs hT hv hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
