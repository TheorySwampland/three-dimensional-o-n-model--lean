module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Product
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Continuity
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Origin

/-! The physical tilt depends on the path radii only. Given the spins
and centers, the remaining path measures have independent drifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory Four.Stream Window
open scoped ENNReal

variable {N : ℕ+} {V E : Type} (G : Graph N V E)
  {m : ℕ} {Δ : ℝ} {H : (Fin m → ℂ) → ℝ}

theorem drift_le (q : Base N V E) (i : Branch E) :
    ‖G.drift q i‖ ≤ ‖q.2 (i.1.1,i.2)‖ := by
  rw [Graph.drift, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (Elevate.norm_A G _ _ _)

variable [Fintype V] [Fintype E] (t : E → ℝ)

def likelihood (Δ : ℝ) (z : Stream.Path N V E m) :=
  ENNReal.ofReal (G.ratio Δ t z / Tilted.mass G t)

theorem measurable_likelihood (m : ℕ) (Δ : ℝ) : Measurable (likelihood (m := m) G t Δ) :=
  ((Lifted.measurable_ratio G t m Δ).div_const _).ennreal_ofReal

theorem invariant_likelihood (m : ℕ) (Δ : ℝ) (q : Base N V E) :
    Invariant (fun y => likelihood (m := m) G t Δ (q,y)) := by
  intro x y h
  have he (i) : (fun j => ‖x i j‖) = fun j => ‖y i j‖ := h i
  unfold likelihood Graph.ratio Graph.k innerRate
  simp only [he]

theorem tilted_path (Δ : ℝ) {F : Stream.Path N V E m → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (G.path Δ ω) ∂Tilted.law G t m Δ) =
      ∫⁻ q, ∫⁻ y, likelihood G t Δ (q,y) * F (q,y)
        ∂Measure.pi fun l => Polar.law m Δ (G.drift q l) ∂G.pool := by
  have h := (measurable_likelihood G t m Δ).mul hF
  have hP := (Convert.continuous_path G m Δ).measurable
  rw [Tilted.law, lintegral_withDensity_eq_lintegral_mul _
    (Tilted.measurable_density G t m Δ).ennreal_ofReal (by exact hF.comp hP)]
  rw [Graph.law, lintegral_prod _ (by exact (h.comp hP).aemeasurable)]
  exact lintegral_congr fun q =>
    (Convert.branch_preserving G m Δ q).lintegral_comp
      (h.comp (measurable_const (a := q) |>.prodMk measurable_id))

theorem physical (hΔ : 0 < Δ) (hH : Measurable H) (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1)
    (e : E) (i : Arm) :
    (∫⁻ ω, ENNReal.ofReal (H ((G.path Δ ω).2 ((e,i.1),i.2))) ∂Tilted.law G t m Δ) ≤
      ∫⁻ ω, ENNReal.ofReal (adjusted Δ H i (read e (G.path Δ ω))) ∂Tilted.law G t m Δ := by
  let l : Branch E := ((e,i.1),i.2)
  have hf : Measurable (fun z : Stream.Path N V E m => ENNReal.ofReal (H (z.2 l))) :=
    (hH.comp ((measurable_pi_apply l).comp measurable_snd)).ennreal_ofReal
  have hg : Measurable (fun z : Stream.Path N V E m =>
      ENNReal.ofReal (adjusted Δ H i (read e z))) :=
    ((measurable_adjusted Δ hH i).comp (Window.continuous_read e m).measurable).ennreal_ofReal
  erw [tilted_path G t Δ hf, tilted_path G t Δ hg]
  refine lintegral_mono fun q => ?_
  exact product_drift (G.drift q) l hΔ (drift_le G q l) hH hp
    ((measurable_likelihood G t m Δ).comp (measurable_const.prodMk measurable_id))
    (invariant_likelihood G t m Δ q)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end
