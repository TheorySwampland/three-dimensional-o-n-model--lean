module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Trial

/-! The complex proof uses the original uniform neighborhood simultaneously for the seed and all layers. -/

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

variable {d : Data E F} {a u : ℝ}
    {Z : ℂ → Hull (Sheet (V × I) F) → Hull (Sheet (V × I) E)}
    {W : ℂ → Hull (Sheet (V × I) E) → Hull (Sheet (V × I) E)}
    {z : ℂ → Hull (Sheet I F) → Hull (Sheet I E)}
    {w : ℂ → Hull (Sheet I E) → Hull (Sheet I E)}

theorem within {G H : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {f : ℂ → G → H}
    (ha : s ≤ a) (hb : r < a)
    (hf : ∀ x ∈ ball (0:ℂ × G) a, AnalyticAt ℂ (Function.uncurry f) x) :
    Within s r f := by
  refine Within.joint ?_
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have ht' : ‖t‖ < s := mem_ball_zero_iff.mp ht
  have hx' : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
  have he : (t,x) ∈ ball (0:ℂ × G) a := by
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt (ht'.trans_le ha) (hx'.trans_lt hb)
  exact (hf _ he).differentiableAt.differentiableWithinAt

variable {r' s' : ℝ}

theorem project_patch (v : V)
    (p : Patch M C b D γ L s r (fun _ => tower (indexed d (V × I))) Z (fun t _ => W t))
    (hb : d.Bounds C b D γ)
    (hs : 0 < s') (hs₀ : s' ≤ s) (hs' : s' ≤ a) (hr : r' ≤ r) (hr' : r' < a)
    (hk : ∀ t ∈ ball (0:ℂ) s', 2*(price C L*‖t‖) ≤ r')
    (hz : ∀ t x, ‖(t,x)‖ < a → z t x = projected v Z t x)
    (hw : ∀ t x, ‖(t,x)‖ < a → w t x = projected v W t x)
    (hi : ∀ x ∈ ball 0 a, AnalyticAt ℂ (Function.uncurry z) x)
    (hl : ∀ x ∈ ball 0 a, AnalyticAt ℂ (Function.uncurry w) x) :
    Patch M C b D γ L s' r' (fun _ => tower (indexed d I)) z (fun t _ => w t) := by
  let d₀ := indexed d I
  refine ⟨hs,hs₀.trans p.unit,p.cost,?_,fun t ht => ?_⟩
  · exact ⟨fun j {_} hf => (extend (d₀.Q j)).differentiable.comp_differentiableOn hf,
      fun j {_} hf => (extend (d₀.S j)).differentiable.comp_differentiableOn hf,
      fun j {_} hf => (extend (d₀.A j)).differentiable.comp_differentiableOn hf,
      fun j {_} hf => (extend (d₀.R j)).differentiable.comp_differentiableOn hf,
      fun {_} hf => (extend d₀.J).differentiable.comp_differentiableOn hf,
      within hs' hr' hi,fun _ => within hs' hr' hl⟩
  exact project_trial v (p.trial _ (ball_subset_ball hs₀ ht)) hb hr (hk t ht) hr'
    ((mem_ball_zero_iff.mp ht).trans_le hs') (hz t) (hw t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
