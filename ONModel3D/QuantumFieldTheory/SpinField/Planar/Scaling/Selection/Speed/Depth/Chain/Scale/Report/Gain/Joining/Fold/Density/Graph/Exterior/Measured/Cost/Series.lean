module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Levels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Apply the moving word bound to the paid endpoint lists. Every coefficient shift within the prescribed window is allowed before the positive shell gain is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant PowerSeries WordJet
open Network.Flow (Frame Wide)
open Meet.Resolvent (Sequence)
open Real (log exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} (o : F.Tables) (u : Wide)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {p : Family ℕ X (Table.Map F.Tone)}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {ε δ : ℝ}


open Network.Flow (Tuning)
open Flow.Joint.Density (bridgeMatrix)

variable {N : Tuning κ}

set_option maxHeartbeats 1800000 in
theorem series (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => Meet.Trajectory.layer (R s)))
    (hp : BoundedCoeff l p) (hF : F.Paid N F.bound) (k : ℕ) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 →
    ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s →
    let f := Read.word o u R p s n x a
    ∀ h : ℕ, (h:ℝ) ≤ B*window w s →
    (∀ i j : κ, testNorm k 1 (bridgeMatrix F f h i j) ≤
      exp (ε*window w s-log 2*((h-1:ℕ):ℝ))) ∧
    (∀ i j, testNorm k 1 (vacuum F f h i j) ≤ exp (ε*window w s-log 2*h)) := by
  obtain ⟨C,hC,h⟩ := Control.levels F B
  filter_upwards [hw.large,uniform o u hw hJ hR hp k C (half_pos hε),
    fixed hw (half_pos hε) (factor F)] with s hs hv hk n hn x hx a ha f m hm
  have h₁ := hv n hn x hx a (ha.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hs)))
  have h₂ := h (window w s) hs m hm
  have ht : factor F * exp (ε/2*window w s) ≤ exp (ε*window w s) := by
    refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have he (v : Flow.Family) (hh : Time.height F v ≤ C*window w s) :
      testNorm k 1 (f v) ≤ F.fee v * exp (ε/2*window w s) :=
    (h₁ v hh).trans (mul_le_mul_of_nonneg_right (load F u v) (Real.exp_pos _).le)
  exact ⟨fun i j => entrance le_rfl ht (scaled_bridge hF (Real.exp_pos _).le
    (fun d e => he _ (h₂ d e).1) i j),fun i j => exit le_rfl ht
      (scaled_vacuum hF (Real.exp_pos _).le (fun d => he _ (h₂ d d).2) i j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
