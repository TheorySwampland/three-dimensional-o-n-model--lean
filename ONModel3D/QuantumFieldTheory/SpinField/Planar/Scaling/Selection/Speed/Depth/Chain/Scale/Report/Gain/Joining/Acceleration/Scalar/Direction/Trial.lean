module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Error
import Mathlib.Tactic.Positivity

/-! Restrict the common contraction estimate to one direction with a smaller working ball. Its price and scale budget remain the same. -/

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

theorem project_trial (v : V) {t : ℂ}
    (h : Trial M C b D γ r u (tower (indexed d (V × I))) (Z t) (fun _ => W t))
    (hb : d.Bounds C b D γ)
    (hs : s ≤ r) (hr : 2*u ≤ s) (hs' : s < a) (ht : ‖t‖ < a)
    (hz : ∀ x, ‖(t,x)‖ < a → z t x = projected v Z t x)
    (hw : ∀ x, ‖(t,x)‖ < a → w t x = projected v W t x) :
    Trial M C b D γ s u (tower (indexed d I)) (z t) (fun _ => w t) := by
  have h₀ : 0 ≤ s := (mul_nonneg zero_le_two h.size).trans hr
  have hk : 0 ≤ slack b D γ * rate b D γ / 2 :=
    (half_pos (mul_pos h.scale.slack_pos h.scale.rate_pos)).le
  have h₁ (x : Hull (Sheet I F)) (hx : ‖x‖ ≤ s) :
      z t x = projected v Z t x := hz _ (by rw [Prod.norm_def]; exact max_lt ht (hx.trans_lt hs'))
  have h₂ (x : Hull (Sheet I E)) (hx : ‖x‖ ≤ s) :
      w t x = projected v W t x := hw _ (by rw [Prod.norm_def]; exact max_lt ht (hx.trans_lt hs'))
  refine ⟨h.scale,tower_bounds _ h.scale.nonneg h.scale.pos
    (indexed_bounds (d := d) I h.scale.nonneg h.scale.pos hb),⟨?_,?_,?_⟩,hr,?_⟩
  · intro j
    have he : W t 0 = 0 := h.regular.zero j
    rw [h₂ _ (by simpa only [norm_zero] using h₀),projected,map_zero,he,map_zero]
  · exact project_error (f := z t) (g := Z t) v d.J hs h₁ hk h.regular.initial
  · intro j
    exact project_error (f := w t) (g := W t) v (d.A j) hs h₂ hk (h.regular.layer j)
  rw [h₁ _ (by simpa only [norm_zero] using h₀),projected,map_zero]
  exact (mul_le_mul_of_nonneg_left (select_le v _) (by positivity : 0 ≤ 1+C^2)).trans h.start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
