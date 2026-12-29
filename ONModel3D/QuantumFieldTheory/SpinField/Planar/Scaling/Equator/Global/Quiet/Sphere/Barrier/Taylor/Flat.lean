module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Taylor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Taylor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round.Flat

/-! The first two curvature coefficients of the rescaled cap have the
same compact support as the cap and a uniform pointwise cubic remainder. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical Filter Set Metric Real
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

private def thirdPartial (Δ : ℝ) (p : ℝ × Point 2) : ℝ :=
  fderiv ℝ (secondPartial Δ) p (1,0)

private theorem third_smooth (Δ : ℝ) : ContDiffOn ℝ ∞ (thirdPartial Δ) domain :=
  ((second_smooth Δ).fderiv_of_isOpen domain_open (by simp)).clm_apply contDiffOn_const

private theorem third_eq (Δ : ℝ) {t : ℝ} {x : Point 2} (ht : (t,x) ∈ domain) :
    iteratedDeriv 3 (fun u => flatWeight Δ u x) t = thirdPartial Δ (t,x) := by
  have hm : ∀ᶠ u in 𝓝 t, (u,x) ∈ domain :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually_mem (domain_open.mem_nhds ht)
  have he : iteratedDeriv 2 (fun u => flatWeight Δ u x) =ᶠ[𝓝 t] fun u => secondPartial Δ (u,x) :=
    hm.mono fun _ hu => second_eq Δ hu
  rw [show (3:ℕ) = 2+1 from rfl, iteratedDeriv_succ, he.deriv_eq]
  exact (along (((second_smooth Δ).contDiffAt (domain_open.mem_nhds ht)).differentiableAt (by simp))).deriv

private def secondCoeff (Δ : ℝ) (x : Point 2) : ℝ :=
  secondPartial Δ (0,x) / 2

private theorem secondCoeff_smooth (Δ : ℝ) : ContDiff ℝ ∞ (secondCoeff Δ) := by
  have h : ContDiffOn ℝ ∞ (fun x : Point 2 => secondPartial Δ (0,x)) univ :=
    (second_smooth Δ).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => domain_mem le_rfl x)
  exact (contDiffOn_univ.mp h).div_const 2

private theorem secondCoeff_zero (Δ : ℝ) {x : Point 2} (hx : x ∉ closedBall 0 2) :
    secondCoeff Δ x = 0 := by
  let f (t : ℝ) := flatWeight Δ t x
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have he : EqOn f (fun _ => (0:ℝ)) (Icc 0 1) := fun _ ht => weight_zero Δ ht hx
  have hd : EqOn (derivWithin f (Icc 0 1)) (fun _ => (0:ℝ)) (Icc 0 1) := by
    intro t ht
    rw [derivWithin_congr he (he ht)]
    change derivWithin (Function.const ℝ (0:ℝ)) (Icc 0 1) t = 0
    rw [derivWithin_const, Pi.zero_apply]
  have h₂ : iteratedDerivWithin 2 f (Icc 0 1) 0 = 0 := by
    rw [show (2:ℕ) = 1+1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hd (hd h0)]
    change derivWithin (Function.const ℝ (0:ℝ)) (Icc 0 1) 0 = 0
    rw [derivWithin_const, Pi.zero_apply]
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((slice_smooth Δ h0.1).of_le (by simp)) h0, second_eq Δ (domain_mem h0.1 x)] at h₂
  simp [secondCoeff,h₂]

private theorem secondCoeff_compact (Δ : ℝ) : HasCompactSupport (secondCoeff Δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Point 2) 2)
    (fun _ hx => not_not.mp fun hy => hx (secondCoeff_zero Δ hy))

theorem flat_tail (Δ : ℝ) {f₁ f₂ : RealTest} {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h : ∀ x, 2 < ‖x‖ → f₁ x = 0 ∧ f₂ x = 0) :
    ∀ x, 2 < ‖x‖ →
      (flatTest Δ hs - flatTest Δ (s := 0) ⟨le_rfl,zero_le_one⟩ - s • f₁ - s^2 • f₂) x = 0 := by
  intro x hx
  have he : x ∉ closedBall (0:Point 2) 2 := by simpa [mem_closedBall,dist_zero_right] using hx
  simp only [sub_apply,smul_apply,smul_eq_mul,flatTest_apply,weight_zero Δ hs he,
    weight_zero Δ (left_mem_Icc.mpr zero_le_one) he,(h x hx).1,(h x hx).2,mul_zero,sub_zero]

theorem flat (Δ : ℝ) :
    ∃ f₁ f₂ : RealTest, ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1),
      (∀ x, 2 < ‖x‖ → f₁ x = 0 ∧ f₂ x = 0) ∧
      (∀ x, |f₁ x| ≤ C ∧ |f₂ x| ≤ C) ∧
      (∀ x, |(flatTest Δ hs - flatTest Δ (s := 0) ⟨le_rfl,zero_le_one⟩ -
        s • f₁ - s^2 • f₂) x| ≤ C*s^3) := by
  let f₁ := flatSlopeTest Δ
  let f₂ := (secondCoeff_compact Δ).toSchwartzMap (secondCoeff_smooth Δ)
  let K := closedBall (0:Point 2) 2
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ (x : Point 2) : f₁ x = flatSlope Δ x := flatSlopeTest_apply Δ x
  have h₂ (x : Point 2) : f₂ x = secondPartial Δ (0,x)/2 := rfl
  have hzero (x : Point 2) (hx : x ∉ K) : f₁ x = 0 ∧ f₂ x = 0 :=
    ⟨(h₁ x).trans (slope_zero Δ hx), secondCoeff_zero Δ hx⟩
  have hsupport (x : Point 2) (hx : 2 < ‖x‖) : f₁ x = 0 ∧ f₂ x = 0 :=
    hzero x (by simpa [K,mem_closedBall,dist_zero_right] using hx)
  let b (p : ℝ × Point 2) := ‖thirdPartial Δ p‖ + |f₁ p.2| + |f₂ p.2|
  have hK : Icc (0:ℝ) 1 ×ˢ K ⊆ domain := fun p hp => domain_mem hp.1.1 p.2
  have hc : ContinuousOn b (Icc (0:ℝ) 1 ×ˢ K) :=
    (((third_smooth Δ).continuousOn.mono hK).norm.add
      (f₁.continuous.comp continuous_snd).abs.continuousOn).add
      (f₂.continuous.comp continuous_snd).abs.continuousOn
  obtain ⟨B,hB⟩ := ((isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn hc).bddAbove
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hbound {t : ℝ} {x : Point 2} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ K) :
      b (t,x) ≤ C := (hB (mem_image_of_mem _ ⟨ht,hx⟩)).trans (le_max_right _ _)
  refine ⟨f₁,f₂,C,hC,fun {s} hs => ⟨hsupport,fun x => ?_,fun x => ?_⟩⟩
  · by_cases hx : x ∈ K
    · have h := hbound h0 hx
      dsimp only [b] at h
      exact ⟨by linarith only [h,norm_nonneg (thirdPartial Δ (0,x)),abs_nonneg (f₂ x)],
        by linarith only [h,norm_nonneg (thirdPartial Δ (0,x)),abs_nonneg (f₁ x)]⟩
    · obtain ⟨h₁,h₂⟩ := hzero x hx
      simp [h₁,h₂,hC.le]
  · by_cases hx : x ∈ K
    · let f (t : ℝ) := flatWeight Δ t x
      have hd (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ k f t :=
        (slice_smooth Δ ht.1).of_le (by simp)
      have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖iteratedDerivWithin 3 f (Icc 0 1) t‖ ≤ C := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hd 3 ht) ht,
          third_eq Δ (domain_mem ht.1 x)]
        have h := hbound ht hx
        dsimp only [b] at h
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans h)
      have hder₁ : iteratedDerivWithin 1 f (Icc 0 1) 0 = f₁ x := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hd 1 h0) h0,
          iteratedDeriv_one,h₁]
        rfl
      have hder₂ : iteratedDerivWithin 2 f (Icc 0 1) 0 = secondPartial Δ (0,x) := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hd 2 h0) h0,
          second_eq Δ (domain_mem h0.1 x)]
      have he : taylorWithinEval f 2 (Icc 0 1) 0 s =
          flatWeight Δ 0 x + s*f₁ x + s^2*f₂ x := by
        rw [taylor_within_apply,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
        norm_num [iteratedDerivWithin_zero,hder₁,hder₂,h₂,f,smul_eq_mul]
        ring
      have ht := taylor_mean_remainder_bound (n := 2) (fun _ ht => (hd 3 ht).contDiffWithinAt) hs hder
      rw [he] at ht
      have ht' : |f s - (flatWeight Δ 0 x + s*f₁ x + s^2*f₂ x)| ≤ C*s^3/2 := by
        norm_num [Real.norm_eq_abs] at ht ⊢
        exact ht
      have hre : (flatTest Δ hs - flatTest Δ (s := 0) ⟨le_rfl,zero_le_one⟩ -
          s • f₁ - s^2 • f₂) x = f s - (flatWeight Δ 0 x + s*f₁ x + s^2*f₂ x) := by
        simp only [sub_apply,smul_apply,smul_eq_mul,flatTest_apply,f]
        ring
      rw [hre]
      exact ht'.trans (div_le_self (mul_nonneg hC.le (pow_nonneg hs.1 _)) (by norm_num))
    · have hh : 2 < ‖x‖ := by simpa [K,mem_closedBall,dist_zero_right] using hx
      rw [flat_tail Δ hs hsupport x hh,abs_zero]
      exact mul_nonneg hC.le (pow_nonneg hs.1 _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end
