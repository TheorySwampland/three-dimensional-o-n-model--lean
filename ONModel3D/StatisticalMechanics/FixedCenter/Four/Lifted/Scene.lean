module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.One

/-! The complex boost at a single node gives the exact exponential
of the leaf pressure increment on all tests of the recorded profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

theorem scene (hs : 0 < s)
    (hi : Integrable (fun x => Endpoint.sceneBoost G t (G.scatter s x)) (G.snap s))
    {F : Scene N V E → ℂ} (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ B)
    (hf : ∀ p, Positive p → ∀ θ, F (G.shot p θ) = F (G.shot p 1)) :
    (∫ x, Endpoint.sceneBoost G t (G.scatter s x) * F (G.scatter s x) ∂G.snap s) =
      ∫ x, (Real.exp (G.gain t s x) : ℂ) * F (G.scatter s x) ∂G.snap s := by
  have h := atNode G t hs (integrable_boost_one G t hs hi) (0 : Fin 1) hF hB hf
  simp_rw [boost_one, ratio_single G t hs, evaluate_one] at h
  have hc := (Convert.continuous_scatter G s).measurable
  have hb : Measurable (fun x => Endpoint.sceneBoost G t (G.scatter s x) * F (G.scatter s x)) :=
    ((Endpoint.continuous_sceneBoost G t).measurable.comp hc).mul (hF.comp hc)
  have hr : Measurable (fun x => (Real.exp (G.gain t s x) : ℂ) * F (G.scatter s x)) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_gain G t hs).exp).mul (hF.comp hc)
  exact (integral_one G hs hb).symm.trans (h.symm.trans (integral_one G hs hr))

theorem path_const (hΔ : 0 < Δ)
    (hi : Integrable (fun ω => G.boost t (G.path Δ ω)) (G.law m Δ)) :
    (∫ ω, G.boost t (G.path Δ ω) ∂G.law m Δ) =
      ((∫ ω, G.ratio Δ t (G.path Δ ω) ∂G.law m Δ) : ℂ) := by
  simpa only [mul_one, integral_complex_ofReal] using
    path G t hΔ hi (F := fun _ => 1) measurable_const (fun _ => le_refl ‖(1:ℂ)‖)
      (fun _ _ _ => rfl)

theorem scene_const (hs : 0 < s)
    (hi : Integrable (fun x => Endpoint.sceneBoost G t (G.scatter s x)) (G.snap s)) :
    (∫ x, Endpoint.sceneBoost G t (G.scatter s x) ∂G.snap s) =
      ((∫ x, Real.exp (G.gain t s x) ∂G.snap s) : ℂ) := by
  simpa only [mul_one, integral_complex_ofReal] using
    scene G t hs hi (F := fun _ => 1) measurable_const (fun _ => le_refl ‖(1:ℂ)‖)
      (fun _ _ _ => rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
