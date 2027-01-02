module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Cover

/-! Choose the real extension away from the common ball independently of the projected analytic formula inside the ball. -/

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

variable {f : V × I → ℝ → E → F} {g : ℂ → Hull (Sheet (V × I) E) → Hull (Sheet (V × I) F)}

local notation "E₀" => Hull (Sheet I E)
local notation "F₀" => Hull (Sheet I F)
local notation "E₁" => Hull (Sheet (V × I) E)
local notation "F₁" => Hull (Sheet (V × I) F)

def projected (v : V) (g : ℂ → E₁ → F₁) (z : ℂ) (x : E₀) : F₀ :=
  extend (select F V I v) (g z (extend (duplicate E V I) x))

def localForm (v : V) (s : ℝ) (f : V × I → ℝ → E → F) (g : ℂ → E₁ → F₁)
    (z : ℂ) (x : E₀) : F₀ :=
  if ‖(z,x)‖ < s then projected v g z x
  else embed _ (parallel (fun i => f (v,i)) z.re (real _ x))

theorem local_at (v : V) (s : ℝ) {z : ℂ} {x : E₀} (h : ‖(z,x)‖ < s) :
    localForm v s f g z x = projected v g z x :=
  ite_eq_left h

theorem real_form [CompleteSpace F] (p : Cover f) (hg : Form (parallel f) g) :
    ∃ s > (0:ℝ), ∀ v : V, ∀ t : ℝ, ∀ x,
      localForm v s f g t (embed _ x) = embed _ (parallel (fun i => f (v,i)) t x) := by
  obtain ⟨s,hs,hh⟩ := Metric.mem_nhds_iff.mp (real_sheet p)
  refine ⟨s,hs,fun v t x => ?_⟩
  rw [localForm]
  split
  · rename_i hx
    have hi : (t,x) ∈ ball (0:ℝ × Sheet I E) s := by
      simpa only [mem_ball,dist_zero_right,Prod.norm_def,Complex.norm_real,embed_norm] using hx
    rw [projected,extend_embed,hg.read,extend_embed,parallel_eq _ (hh hi v)]
  rw [Complex.ofReal_re,real_embed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
