module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Conditional

/-! Transfer a single middle-row test between two exterior configurations
by the exponential of the negative loss, os/vector/surface.md, lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory Separation

variable {N : ℕ+} {β : ℝ}

theorem Panel.density_fill (P : Panel) (hβ : 0 ≤ β) (σ : SpinConfiguration N)
    (η : Pattern N P.interior) (x : Pattern N P.base) :
    P.density hβ (fillRegion P.interior σ η) x = P.density hβ σ x := by
  unfold Panel.density
  unfold Panel.interior at η ⊢
  rw [rowAt_left P.flat P.t (2*P.r), rowAt_right P.flat P.t (2*P.r)]

theorem Panel.transfer (P : Panel) (hβ : 0 ≤ β) (σ τ : SpinConfiguration N)
    (F : C(Pattern N P.base,ℝ)) (hf : ∀ x, 0 ≤ F x) :
    (∫ ξ, F (P.row ξ) * Real.exp (-P.loss hβ ξ τ) ∂(updateLaw β P.interior σ).toMeasure) ≤
      Real.exp (2 * P.expense β) * ∫ ξ, F (P.row ξ) ∂(updateLaw β P.interior τ).toMeasure := by
  have hc (ω : SpinConfiguration N) : Continuous (P.density hβ ω) :=
    continuous_curry ω (P.continuous_density hβ)
  let G : C(Pattern N P.base,ℝ) :=
    ⟨fun x => F x * (P.density hβ τ x / P.density hβ σ x),
      F.continuous.mul ((hc τ).div (hc σ) fun x => (P.density_pos hβ σ x).ne')⟩
  have hg (x) : 0 ≤ G x :=
    mul_nonneg (hf x) (div_nonneg (P.density_pos hβ τ x).le (P.density_pos hβ σ x).le)
  have he (x) : G x * P.density hβ σ x = F x * P.density hβ τ x := by
    simp only [G, ContinuousMap.coe_mk, mul_assoc, div_mul_cancel₀ _ (P.density_pos hβ σ x).ne']
  have hi : (∫ ξ, F (P.row ξ) * Real.exp (-P.loss hβ ξ τ) ∂(updateLaw β P.interior σ).toMeasure) =
      ∫ ξ, G (P.row ξ) ∂(updateLaw β P.interior σ).toMeasure := by
    let H : C(SpinConfiguration N,ℝ) :=
      ⟨fun ξ => F (P.row ξ) * Real.exp (-P.loss hβ ξ τ),
        (F.continuous.comp P.continuous_row).mul
          ((P.continuous_loss hβ).comp (continuous_id.prodMk continuous_const)).neg.rexp⟩
    let K : C(SpinConfiguration N,ℝ) := ⟨fun ξ => G (P.row ξ), G.continuous.comp P.continuous_row⟩
    change (∫ ξ, H ξ ∂(updateLaw β P.interior σ).toMeasure) =
      ∫ ξ, K ξ ∂(updateLaw β P.interior σ).toMeasure
    rw [integral_updateLaw, integral_updateLaw]
    simp only [resample, finiteExpectation, H, K, G, ContinuousMap.coe_mk, P.loss_eq,
      neg_sub, Real.exp_sub, Real.exp_log (P.density_pos hβ _ _), P.density_fill]
  rw [hi, two_mul, Real.exp_add, mul_assoc]
  refine (P.update_bounds hβ σ G hg).1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  simp only [he]
  exact (P.update_bounds hβ τ F hf).2

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
