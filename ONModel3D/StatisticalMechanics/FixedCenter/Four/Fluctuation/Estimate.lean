module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Physical
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Free
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Cauchy
import Mathlib.Tactic.Positivity

/-! Combine the physical comparison and the insertion estimate.
Restoring the event under the free law gives a square-root estimate
for any bounded path test, with no restriction on its angular dependence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory Four.Stream Window
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] {G : Graph N V E} {t : E → ℝ}
  {m : ℕ} {Δ : ℝ} {e : E} {H : (Fin m → ℂ) → ℝ}

theorem majorize (h : Radial.Control G t m Δ e) (hs : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    {f g : Sample m → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hr : Radial.Test f)
    (hg : Measurable g) (hu : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x, f x ≤ bound G.β x * g x) :
    Integrable (fun ω => f (read e (G.path Δ ω))) (Tilted.law G t m Δ) ∧
    (∫ ω, f (read e (G.path Δ ω)) ∂Tilted.law G t m Δ) ≤
      ∫ x, bound G.β x ^ 2 * g x ∂law G.β m Δ := by
  have hb (x : Sample m) : 0 ≤ bound G.β x := (Window.bound_pos G.β x).le
  obtain ⟨hi,hl⟩ := Buffer.comparison (μ := law G.β m Δ) (f := fun x => bound G.β x * f x)
    ((Buffer.continuous_bound _).measurable.mul hf) (fun x => mul_nonneg (hb x) (hp x))
    (fun x => (mul_le_mul_of_nonneg_left (he x) (hb x)).trans_eq (by rw [sq, mul_assoc]))
    (square_bound G.pos h.size hs hg hu).1 le_rfl
  obtain ⟨hj,hk⟩ := h.estimate hf hp hr hi
  exact ⟨hj,hk.trans hl⟩

theorem radial (h : Radial.Control G t m Δ e) (hs : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    {f : Sample m → ℝ} (hf : Measurable f) (hp : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hr : Radial.Test f) :
    (∫ ω, f (read e (G.path Δ ω)) ∂Tilted.law G t m Δ) ≤
      √(Buffer.constant G.β) * √(∫ x, f x ∂law G.β m Δ) := by
  have he (x) := le_mul_of_one_le_left (hp x).1 (bound_one G.pos x)
  exact (majorize h hs hf (fun x => (hp x).1) hr hf hp he).2.trans
    (square_bound G.pos h.size hs hf hp).2

theorem estimate (h : Radial.Control G t m Δ e) (hs : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    (hH : Measurable H) (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1) (i : Arm) :
    (∫ ω, H ((G.path Δ ω).2 ((e,i.1),i.2)) ∂Tilted.law G t m Δ) ≤
      √(Buffer.constant G.β) * √(∫ x, H (x.2 i) ∂law G.β m Δ) := by
  let g (x : Sample m) := average Δ H (radii (x.2 i))
  have hm : Measurable (fun x : Sample m => x.2 i) := (measurable_pi_apply i).comp measurable_snd
  have hg : Measurable g :=
    (measurable_average Δ hH).comp (continuous_radii.measurable.comp hm)
  have hu (x) : g x ∈ Set.Icc (0:ℝ) 1 := average_mem Δ hH hp _
  have hn (x) : 0 ≤ adjusted Δ H i x := mul_nonneg (Real.exp_pos _).le (hu x).1
  have he (x) : adjusted Δ H i x ≤ bound G.β x * g x :=
    mul_le_mul_of_nonneg_right (exp_le G.pos x i) (hu x).1
  obtain ⟨hi,hl⟩ := majorize h hs (measurable_adjusted Δ hH i) hn
    (adjusted_radial Δ H i) hg hu he
  have hx := physical G t h.size hH hp e i
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hn _)] at hx
  have hz : Measurable (fun ω : World N V E m => H ((G.path Δ ω).2 ((e,i.1),i.2))) :=
    hH.comp ((measurable_pi_apply _).comp (Convert.continuous_path G m Δ).measurable.snd)
  have hv := Reload.of_lintegral_le hz (fun _ => (hp _).1) (integral_nonneg fun _ => hn _) hx
  refine (hv.2.trans hl).trans ?_
  refine le_trans (square_free G.β h.size hH hp i).ge ?_
  exact (square_bound G.pos h.size hs (by exact hH.comp hm) (fun _ => hp _)).2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end
