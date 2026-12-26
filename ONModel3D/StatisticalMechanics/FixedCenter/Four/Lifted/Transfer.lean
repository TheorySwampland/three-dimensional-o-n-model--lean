module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Control
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.World

/-! Every single-time profile has exactly the corresponding leaf tilt
under the full mesh weight. This includes all measurable bounded
tests of the single-time log gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

theorem transfer (ht : ∀ e, |t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) (j : Fin m)
    {F : Scene N V E → ℂ} (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ B)
    (hf : ∀ p, Positive p → ∀ θ, F (G.shot p θ) = F (G.shot p 1)) :
    (∫ ω, (G.ratio Δ t (G.path Δ ω) : ℂ) * F (Convert.evaluate j (G.path Δ ω)) ∂G.law m Δ) =
      ∫ x, (Real.exp (G.gain t (Polar.time Δ j) x) : ℂ) * F (G.scatter (Polar.time Δ j) x)
        ∂G.snap (Polar.time Δ j) := by
  have hi := Endpoint.integrable_boost G ht hΔ hb
  have hs := Convert.time_pos hΔ j
  have hsi := Endpoint.integrable_sceneBoost G ht hs (Endpoint.time_small zero_le_one hΔ hb j)
  exact (atNode G t hΔ hi j hF hB hf).trans
    ((Endpoint.project_world G ht hΔ hb j hF hB).trans (scene G t hs hsi hF hB hf))

theorem transfer_real (ht : ∀ e, |t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) (j : Fin m)
    {F : Scene N V E → ℝ} (hF : Measurable F) (hB : ∀ z, |F z| ≤ B)
    (hf : ∀ p, Positive p → ∀ θ, F (G.shot p θ) = F (G.shot p 1)) :
    (∫ ω, G.ratio Δ t (G.path Δ ω) * F (Convert.evaluate j (G.path Δ ω)) ∂G.law m Δ) =
      ∫ x, Real.exp (G.gain t (Polar.time Δ j) x) * F (G.scatter (Polar.time Δ j) x)
        ∂G.snap (Polar.time Δ j) := by
  have h := transfer G t ht hΔ hb j (B := B) (F := fun z => (F z : ℂ))
    (Complex.continuous_ofReal.measurable.comp hF)
    (fun z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB z)
    (fun p hp θ => congrArg Complex.ofReal (hf p hp θ))
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_inj] using h

theorem transfer_gain (ht : ∀ e, |t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) (j : Fin m)
    {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    (∫ ω, G.ratio Δ t (G.path Δ ω) * f (G.gain t (Polar.time Δ j) (now ω (j.val+1))) ∂G.law m Δ) =
      ∫ x, Real.exp (G.gain t (Polar.time Δ j) x) * f (G.gain t (Polar.time Δ j) x)
        ∂G.snap (Polar.time Δ j) := by
  have hs := Convert.time_pos hΔ j
  have h := transfer_real G t ht hΔ hb j (F := fun z => f (score G t (Polar.time Δ j) z))
    (hf.comp (measurable_score G t _)) (fun _ => hB _)
    (fun p hp θ => by rw [score_shot G t hs hp, score_shot G t hs hp])
  simpa only [Convert.evaluate_path, score_scatter G t hs] using h

theorem transfer_one (ht : ∀ e, |t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) (j : Fin m) :
    (∫ ω, G.ratio Δ t (G.path Δ ω) ∂G.law m Δ) =
      ∫ x, Real.exp (G.gain t (Polar.time Δ j) x) ∂G.snap (Polar.time Δ j) := by
  simpa only [mul_one] using transfer_gain G t ht hΔ hb j (f := fun _ => 1)
    measurable_const (fun _ => le_refl |(1:ℝ)|)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
