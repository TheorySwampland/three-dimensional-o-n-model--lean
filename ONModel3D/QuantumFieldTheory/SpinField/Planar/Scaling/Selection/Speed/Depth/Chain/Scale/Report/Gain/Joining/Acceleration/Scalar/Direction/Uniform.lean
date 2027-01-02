module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Family

/-! Solve the analytic recursion on the combined index and read the real solution on a common neighborhood of the origin. -/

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

include p q

omit [CompleteSpace F] in
theorem uniform_reads (hs : 0 < s)
    (u : ∀ v, Common M C b D γ L s r d (fun i => seed (v,i)) (step v)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, (u v).Reads t := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [ht.eventually (ball_mem_nhds _ hs),real_near p (Common.size C L),
    real_near q (Common.size C L)] with t ht hf hg v
  refine ⟨ht,fun m i => ?_,fun m i j hj => ?_⟩
  · change (u v).curve.activity m t 0 i = _
    rw [(u v).curve.first ht m]
    exact hf v _ ((u v).input_bound ht m) i
  change (u v).curve.activity m t (j+1) i = _
  rw [(u v).curve.step_eq ht m j hj]
  exact hg v _ ((u v).common_le ht m j) i

theorem uniform (hs : Budget M C b D γ) (hb : d.Bounds C b D γ)
    (hj : ∀ k x, fderiv ℝ (Function.uncurry (seed k)) 0 (0,x) = d.J x)
    (he : ∀ v j x, fderiv ℝ (Function.uncurry (step v)) 0 (0,x) = d.A j x)
    (hz : ∀ k, seed k 0 0 = 0)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, step v t 0 = 0) :
    ∃ L s r, ∃ u : ∀ v, Common M C b D γ L s r d (fun i => seed (v,i)) (step v),
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, (u v).Reads t := by
  have h₁ (x : Sheet (V × I) F) :
      fderiv ℝ (Function.uncurry global₀) 0 (0,x) = (indexed d (V × I)).J x :=
    lp.ext (funext fun k => (partial_apply p k (p.component k) x).trans (hj k _))
  have h₂ (j : ℕ) (x : Sheet (V × I) E) :
      fderiv ℝ (Function.uncurry global₁) 0 (0,x) = (indexed d (V × I)).A j x :=
    lp.ext (funext fun k => (partial_apply q k (q.component k) x).trans (he k.1 j _))
  obtain ⟨L,s,r,⟨u⟩⟩ := analytic hs (indexed_bounds (V × I) hs.nonneg hs.pos hb)
    p.expansion.analyticAt q.expansion.analyticAt h₁ h₂ (parallel_zero seed hz)
    (hu.mono fun _ ht => parallel_zero _ (fun k => ht k.1))
  obtain ⟨s',r',hs',hv⟩ := families p q hb he u
  exact ⟨L,s',r',fun v => (hv v).some,uniform_reads p q hs' _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
