module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Radius

/-! Obtain a separate scalar common family for each direction with exactly the same price, disk and working radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction

open Filter Metric
open scoped Classical Topology NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V I : Type} {C b D γ L s r K : ℝ} {M : ℕ}

set_option maxHeartbeats 900000

variable [CompleteSpace E] [CompleteSpace F] {d : Data E F}
    {seed : V × I → ℝ → F → E} {step : V → ℝ → E → E}
    (p : Cover seed) (q : Cover (fun k : V × I => step k.1))

local notation "global₀" => parallel seed
local notation "global₁" => parallel (fun k : V × I => step (Prod.fst k))

include p q in
theorem families (hd : d.Bounds C b D γ)
    (he : ∀ v j x, fderiv ℝ (Function.uncurry (step v)) 0 (0,x) = d.A j x)
    (u : Curve M C b D γ L s r (indexed d (V × I)) global₀ global₁) :
    ∃ s' r', 0 < s' ∧ ∀ v, Nonempty (Common M C b D γ L s' r' d
      (fun i => seed (v,i)) (step v)) := by
  obtain ⟨a,ha,z,hz⟩ := forms p u.seed_form
  obtain ⟨b₁,hb,w,hw⟩ := forms q u.step_form
  obtain ⟨s',r',hs₀,hs,hs',hr,hr',hk⟩ := radius u.path.patch (lt_min ha hb)
  refine ⟨s',r',hs₀,fun v => ?_⟩
  obtain ⟨hf,hf',hf''⟩ := hz v
  obtain ⟨hg,hg',hg''⟩ := hw v
  have hp := project_patch (z := z v) (w := w v) v u.path.patch hd hs₀ hs hs' hr hr' hk
    (fun t x h => hf'' t x (lt_min_iff.mp h).1)
    (fun t x h => hg'' t x (lt_min_iff.mp h).2)
    (fun x hx => hf' x (ball_subset_ball (min_le_left ..) hx))
    (fun x hx => hg' x (ball_subset_ball (min_le_right ..) hx))
  exact ⟨⟨he v,slice p v,slice q v,⟨z v,w v,hf,hg,hp.family.some⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
