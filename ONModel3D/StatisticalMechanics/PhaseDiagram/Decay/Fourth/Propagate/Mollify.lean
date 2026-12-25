module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Segment
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A controlled functional which vanishes on all small cores near the support of a
smooth function vanishes on this function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Metric MeasureTheory BoundedContinuousFunction
open scoped ContDiff Laplacian Topology

theorem exists_core {s : ℝ} (hs : 0 < s) :
    ∃ F : Space → Bounded, Continuous F ∧ ∀ x, ⇑(F x) = core s x := by
  obtain ⟨b,hb⟩ := exists_bounded core_smooth.smooth.continuous core_smooth.compact
  have hu : UniformContinuous b := by
    rw [hb]
    exact core_smooth.compact.uniformContinuous_of_continuous core_smooth.smooth.continuous
  refine ⟨fun x => b.compContinuous ⟨fun y => s⁻¹ • y - s⁻¹ • x,by fun_prop⟩,?_,fun x => ?_⟩
  · refine Metric.continuous_iff.mpr fun x ε hε => ?_
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (by positivity)
    refine ⟨s*δ,by positivity,fun z hz => ?_⟩
    refine lt_of_le_of_lt ((dist_le (by positivity)).mpr fun y => (h ?_).le) (half_lt_self hε)
    change dist (s⁻¹ • y - s⁻¹ • z) (s⁻¹ • y - s⁻¹ • x) < δ
    rw [dist_sub_left,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr hs).le,inv_mul_lt_iff₀ hs]
    exact hz
  · funext y
    change b (s⁻¹ • y - s⁻¹ • x) = _
    rw [hb]
    rfl

theorem core_average {k : Space → ℝ} {s : ℝ} (hs : 0 < s) (y : Space) :
    ∫ x, k x * core s x y = s^3 * ∫ z, k (y - s • z) * (Δ newton) z := by
  have h1 := integral_sub_left_eq_self
    (fun u : Space => k (y - u) * (Δ newton) (s⁻¹ • u)) volume y
  have h2 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space)
    (fun z => k (y - s • z) * (Δ newton) z) (R := s) (hR := hs.le)
  simp only [sub_sub_cancel,smul_inv_smul₀ hs.ne',finrank_euclideanSpace,Fintype.card_fin,
    smul_eq_mul] at h1 h2
  rw [← h2,← h1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [core,smul_sub]

theorem vanish_smooth {ℓ : (Space → ℝ) →ₗ[ℝ] ℝ} (hℓ : Controlled ℓ) {k : Space → ℝ}
    (hk : Smooth k) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ s, 0 < s → s ≤ δ → ∀ x ∈ tsupport k, ℓ (core s x) = 0) : ℓ k = 0 := by
  obtain ⟨A,hA⟩ := hk.compact.isCompact.isBounded.exists_norm_le
  obtain ⟨L,hL⟩ := hℓ.lift (A+1)
  obtain ⟨K,hK⟩ := exists_bounded hk.smooth.continuous hk.compact
  have hKL : L K = ℓ k := by
    rw [hL K fun x hx => ?_,hK]
    rw [hK] at hx
    linarith [hA x (subset_tsupport k hx)]
  have hu := hk.compact.uniformContinuous_of_continuous hk.smooth.continuous
  set I := ∫ z, ‖(Δ newton) z‖ with hI
  have pI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hi : Integrable (Δ newton) :=
    core_smooth.smooth.continuous.integrable_of_hasCompactSupport core_smooth.compact
  have hb (ε : ℝ) (hε : 0 < ε) : |(∫ z, (Δ newton) z) * ℓ k| ≤ ‖L‖ * (ε * I) := by
    obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
    set s := min (min δ 1) (η/2) with hsd
    have hs : 0 < s := by positivity
    have s1 : s ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have s2 : s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have s3 : s ≤ η/2 := min_le_right _ _
    obtain ⟨F,cF,hF⟩ := exists_core hs
    have hc : Integrable fun x => k x • F x :=
      (hk.smooth.continuous.smul cF).integrable_of_hasCompactSupport hk.compact.smul_right
    have h0 : L (∫ x, k x • F x) = 0 := by
      rw [← L.integral_comp_comm hc]
      refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
      change L (k x • F x) = 0
      rw [map_smul]
      by_cases hx : x ∈ tsupport k
      · rw [hL (F x) fun y hy => ?_,hF,hz s hs s1 x hx,smul_zero]
        rw [hF] at hy
        have := core_support hs hy
        have := norm_le_norm_add_norm_sub' y x
        linarith [hA x hx]
      · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
    have hd : ‖(∫ z, (Δ newton) z) • K - (s^3)⁻¹ • ∫ x, k x • F x‖ ≤ ε * I := by
      refine (norm_le (by positivity)).mpr fun y => ?_
      have h1 : (∫ x, k x • F x) y = s^3 * ∫ z, k (y - s • z) * (Δ newton) z := by
        rw [← core_average hs]
        have := (evalCLM ℝ y).integral_comp_comm hc
        refine this.symm.trans (integral_congr_ae (.of_forall fun x => ?_))
        change k x * F x y = _
        rw [hF]
      change ‖(∫ z, (Δ newton) z) * K y - (s^3)⁻¹ * (∫ x, k x • F x) y‖ ≤ _
      have hj : Integrable fun z => k (y - s • z) * (Δ newton) z :=
        ((hk.smooth.continuous.comp (by fun_prop)).mul
          core_smooth.smooth.continuous).integrable_of_hasCompactSupport
            core_smooth.compact.mul_left
      rw [h1,inv_mul_cancel_left₀ (by positivity),hK,← integral_mul_const,
        ← integral_sub (hi.mul_const _) hj,hI,← integral_const_mul]
      refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (.of_forall fun z => ?_)
      rw [mul_comm _ (k y),← sub_mul,norm_mul]
      by_cases hz1 : 1 < ‖z‖
      · rw [core_far hz1]; simp
      · refine mul_le_mul_of_nonneg_right (le_of_lt ?_) (norm_nonneg _)
        rw [← dist_eq_norm]
        refine h ?_
        rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg hs.le]
        nlinarith
    have h2 := L.le_opNorm_of_le hd
    rwa [map_sub,map_smul,map_smul,h0,smul_zero,sub_zero,hKL] at h2
  have h0 : |(∫ z, (Δ newton) z) * ℓ k| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : 0 < ‖L‖ * I + 1 := by positivity
    have h2 := hb (ε / (‖L‖ * I + 1)) (by positivity)
    refine h2.trans ?_
    rw [zero_add,show ‖L‖ * (ε / (‖L‖ * I + 1) * I) = ε * ((‖L‖ * I) / (‖L‖ * I + 1)) by ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one h1).mpr (by linarith))
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp h0)).resolve_left core_mass

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
