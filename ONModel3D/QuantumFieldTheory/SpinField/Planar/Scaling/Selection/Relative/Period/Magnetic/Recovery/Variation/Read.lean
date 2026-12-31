module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Variation.Coefficient

/-! Equality of the moving tests gives equality of the corresponding
independent variations on the same arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Variation

open Filter MvPowerSeries Module
open Magnetic.Germ (formal specialize specialize_tail)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing read_box)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) × ℝ → ℝ} {p q : (ι → ℝ) → ℝ}
    {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)

theorem tested (h : AnalyticAt ℝ f (0,0)) (L : Dual ℝ (Jet ℂ n)) :
    HasDerivAt (fun t => L (specialize ψ (formal (slice f t))))
      (L (specialize ψ (formal (variation f)))) 0 := by
  have he (x : MvPowerSeries ι ℝ) :
      L (specialize ψ x) = ∑ d ∈ Jet.box ι M, coeff d x * L (∏ i, specialize ψ (X i)^d i) := by
    rw [read_box _ (specialize_tail ψ),map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  simp only [he]
  exact HasDerivAt.fun_sum fun d _ => (derivative h d).mul_const _

theorem swap (hf : AnalyticAt ℝ f (0,0)) (hg : AnalyticAt ℝ g (0,0))
    (he : ∀ᶠ t in 𝓝 0, specialize ψ (formal (slice f t)) = specialize ψ (formal (slice g t))) :
    specialize ψ (formal (variation f)) = specialize ψ (formal (variation g)) := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  exact (tested ψ hf L).unique ((tested ψ hg L).congr_of_eventuallyEq
    (he.mono fun t ht => congrArg L ht))

omit [DecidableEq ι] in
theorem variation_eq (hf : AnalyticAt ℝ f (0,0))
    (hp : ∀ᶠ z in 𝓝 0, HasDerivAt (fun t => f (z,t)) (p z) 0) :
    variation f =ᶠ[𝓝 0] p := by
  have ht : Tendsto (fun z : ι → ℝ => (z,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hp,ht.eventually hf.eventually_analyticAt] with z hz ha
  have h : HasFDerivAt (fun t => f (z,t))
      ((fderiv ℝ f (z,0)).comp (ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ)) 0 :=
    ha.differentiableAt.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right z 0)
  exact h.hasDerivAt.unique hz

theorem differentiate (hf : AnalyticAt ℝ f (0,0)) (hg : AnalyticAt ℝ g (0,0))
    (he : ∀ᶠ t in 𝓝 0, specialize ψ (formal (slice f t)) = specialize ψ (formal (slice g t)))
    (hp : ∀ᶠ z in 𝓝 0, HasDerivAt (fun t => f (z,t)) (p z) 0)
    (hq : ∀ᶠ z in 𝓝 0, HasDerivAt (fun t => g (z,t)) (q z) 0) :
    specialize ψ (formal p) = specialize ψ (formal q) := by
  rw [← Magnetic.Germ.congr (variation_eq hf hp),← Magnetic.Germ.congr (variation_eq hg hq)]
  exact swap ψ hf hg he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Variation
end
