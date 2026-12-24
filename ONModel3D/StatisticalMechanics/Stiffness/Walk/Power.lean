module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The power of a function whose product with a decreasing weight is the integral of a
nonnegative rate. The product of the weight and the power is absolutely continuous,
so the power obeys the chain rule without a derivative at every point,
continuity/scalar-variance/potential.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {T B p : ℝ} {S σ φ f D G : ℝ → ℝ}

/-- The convexity of a power against the square of the difference of its root. -/
theorem sq_root_le {p v w : ℝ} (hp : 2 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (v ^ (p / 2) - w ^ (p / 2)) ^ 2 + p * v ^ (p - 1) * w - (p - 1) * v ^ p ≤ w ^ p := by
  have h2 {u : ℝ} (hu : 0 ≤ u) : (u ^ (p / 2)) ^ 2 = u ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num
  rcases hv.eq_or_lt with rfl | hv0
  · rw [Real.zero_rpow (by linarith : p / 2 ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0),
      Real.zero_rpow (by linarith : p ≠ 0), zero_sub, neg_sq, h2 hw]
    simp
  have h3 : v ^ (p / 2) + p / 2 * v ^ (p / 2 - 1) * (w - v) ≤ w ^ (p / 2) := by
    have h4 := one_add_mul_self_le_rpow_one_add (s := w / v - 1)
      (by linarith [div_nonneg hw hv]) (show 1 ≤ p / 2 by linarith)
    rw [add_sub_cancel, Real.div_rpow hw hv, le_div_iff₀ (Real.rpow_pos_of_pos hv0 _)] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [Real.rpow_sub_one hv0.ne']
    field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hv (p / 2))
  have h6 : v ^ (p / 2) * v ^ (p / 2 - 1) = v ^ (p - 1) := by
    rw [← Real.rpow_add hv0]
    ring_nf
  have h7 : v ^ (p - 1) * v = v ^ p := by
    rw [← Real.rpow_add_one hv0.ne']
    ring_nf
  have h8 := h2 hv
  have h9 := h2 hw
  have h10 : v ^ (p / 2) * (v ^ (p / 2) + p / 2 * v ^ (p / 2 - 1) * (w - v)) =
      v ^ p + p / 2 * (v ^ (p - 1) * w - v ^ p) := by
    linear_combination h8 + p / 2 * (w - v) * h6 - p / 2 * h7
  rw [h10] at h5
  linarith

theorem integrableOn_of_descent {u : ℝ} (hu : u ∈ Ioo 0 T)
    (hS : ∀ θ ∈ Ico 0 T, HasDerivAt S (-σ θ) θ) (hσ : ∀ θ ∈ Ico 0 T, 0 ≤ σ θ) :
    IntervalIntegrable σ volume 0 u ∧ ∀ θ ∈ Icc 0 u, S θ = S 0 - ∫ t in (0:ℝ)..θ, σ t := by
  have hsub {t : ℝ} (ht : t ∈ Icc 0 u) : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hu.2⟩
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivAt (fun t => -S t) (σ t) t := by
    simpa using (hS t ht).fun_neg
  have hc : ContinuousOn (fun t => -S t) (Icc 0 u) :=
    fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
  have hi : IntegrableOn σ (Ioc 0 u) := intervalIntegral.integrableOn_deriv_of_nonneg hc
    (fun t ht => hd t (hsub ⟨ht.1.le, ht.2.le⟩)) fun t ht => hσ t (hsub ⟨ht.1.le, ht.2.le⟩)
  have hii : IntervalIntegrable σ volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le).mpr hi
  refine ⟨hii, fun θ hθ => ?_⟩
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
    (hc.mono (Icc_subset_Icc_right hθ.2)) (fun t ht => hd t (hsub ⟨ht.1.le, ht.2.le.trans hθ.2⟩))
    (hii.mono_set (by rw [uIcc_of_le hθ.1, uIcc_of_le hu.1.le]; exact Icc_subset_Icc_right hθ.2))
  rw [h1]
  ring

/-- The weighted power between the start and an earlier time than the end. -/
theorem power_at (hp : 1 ≤ p) (hS : ∀ θ ∈ Ico 0 T, HasDerivAt S (-σ θ) θ)
    (hσ : ∀ θ ∈ Ico 0 T, 0 ≤ σ θ) (hpos : ∀ θ ∈ Ico 0 T, 0 < S θ)
    (hφ : IntegrableOn φ (Ioo 0 T))
    (hf : ∀ θ ∈ Ico 0 T, S θ * f θ = ∫ t in θ..T, φ t) (hfB : ∀ θ ∈ Ico 0 T, f θ ∈ Icc 0 B)
    {u : ℝ} (hu : u ∈ Ioo 0 T) :
    IntervalIntegrable (fun θ => p * f θ ^ (p - 1) * φ θ - (p - 1) * σ θ * f θ ^ p) volume 0 u ∧
      ∫ θ in (0:ℝ)..u, (p * f θ ^ (p - 1) * φ θ - (p - 1) * σ θ * f θ ^ p) =
        S 0 * f 0 ^ p - S u * f u ^ p := by
  have hT : 0 < T := hu.1.trans hu.2
  have hsub {t : ℝ} (ht : t ∈ Icc 0 u) : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hu.2⟩
  have hI : uIcc 0 u = Icc 0 u := uIcc_of_le hu.1.le
  have hφT : IntervalIntegrable φ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hφ
  have hφu : IntervalIntegrable φ volume 0 u := hφT.mono_set (by
    rw [hI, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hu.2.le)
  let Γ (θ : ℝ) := (∫ t in (0:ℝ)..T, φ t) - ∫ t in (0:ℝ)..θ, φ t
  have hΓ (θ : ℝ) (hθ : θ ∈ Ico 0 T) : S θ * f θ = Γ θ := by
    rw [hf θ hθ, ← intervalIntegral.integral_interval_sub_left hφT (hφT.mono_set (by
      rw [uIcc_of_le hθ.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hθ.2.le))]
  have hconst (c : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 u :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hzero : (0:ℝ) ∈ uIcc 0 u := left_mem_uIcc
  have hacΓ : AbsolutelyContinuousOnInterval Γ 0 u :=
    (hconst _).sub (hφu.absolutelyContinuousOnInterval_intervalIntegral hzero)
  obtain ⟨hσi, hSeq⟩ := integrableOn_of_descent hu hS hσ
  have hacS : AbsolutelyContinuousOnInterval S 0 u :=
    ((hconst (S 0)).sub (hσi.absolutelyContinuousOnInterval_intervalIntegral hzero)).congr
      fun θ hθ => (hSeq θ (hI ▸ hθ)).symm
  have hSc : ContinuousOn S (Icc 0 u) :=
    fun t ht => (hS t (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hu.1.le) hSc
  obtain ⟨M, hM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu.1.le) hSc
  have hm0 := hpos m (hsub hm)
  have hinv : ContDiffOn ℝ 1 (fun x : ℝ => x⁻¹) (Icc (S m) (S M)) :=
    contDiffOn_id.inv fun x hx => (hm0.trans_le hx.1).ne'
  obtain ⟨K₁, hK₁⟩ := hinv.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hacI : AbsolutelyContinuousOnInterval (fun θ => (S θ)⁻¹) 0 u :=
    hK₁.comp_absolutelyContinuousOnInterval (fun θ hθ => ⟨hmin (hI ▸ hθ), hmax (hI ▸ hθ)⟩) hacS
  have hfeq (θ : ℝ) (hθ : θ ∈ Ico 0 T) : Γ θ * (S θ)⁻¹ = f θ := by
    rw [← hΓ θ hθ, mul_comm (S θ), mul_assoc, mul_inv_cancel₀ (hpos θ hθ).ne', mul_one]
  have hacf : AbsolutelyContinuousOnInterval f 0 u :=
    (hacΓ.mul hacI).congr fun θ hθ => hfeq θ (hsub (hI ▸ hθ))
  have hpow : ContDiffOn ℝ 1 (fun x : ℝ => x ^ p) (Icc 0 B) := by
    have h1 := Real.contDiff_rpow_const_of_le (p := p) (n := 1) (by exact_mod_cast hp)
    exact h1.contDiffOn
  obtain ⟨K₂, hK₂⟩ := hpow.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hacp : AbsolutelyContinuousOnInterval (fun θ => f θ ^ p) 0 u :=
    hK₂.comp_absolutelyContinuousOnInterval (fun θ hθ => hfB θ (hsub (hI ▸ hθ))) hacf
  have hach := hacS.mul hacp
  have hder : ∀ᵐ θ, θ ∈ uIoc 0 u → deriv (S * fun θ => f θ ^ p) θ =
      -(p * f θ ^ (p - 1) * φ θ - (p - 1) * σ θ * f θ ^ p) := by
    filter_upwards [hφT.ae_hasDerivAt_integral] with θ h1 hθ
    rw [uIoc_of_le hu.1.le] at hθ
    have hθ' : θ ∈ Ioo 0 T := ⟨hθ.1, hθ.2.trans_lt hu.2⟩
    have hθ'' : θ ∈ Ico 0 T := ⟨hθ'.1.le, hθ'.2⟩
    have h2 := h1 (by rw [uIcc_of_le hT.le]; exact ⟨hθ'.1.le, hθ'.2.le⟩) 0 left_mem_uIcc
    have h3 : HasDerivAt Γ (-φ θ) θ := h2.const_sub _
    have hs := hpos θ hθ''
    have h4 := h3.fun_div (hS θ hθ'') hs.ne'
    have h5 : f =ᶠ[𝓝 θ] fun θ => Γ θ / S θ := by
      filter_upwards [Ioo_mem_nhds hθ'.1 hθ'.2] with t ht
      rw [div_eq_mul_inv, hfeq t ⟨ht.1.le, ht.2⟩]
    have h6 := h4.congr_of_eventuallyEq h5
    have h7 := (hS θ hθ'').mul (h6.rpow_const (p := p) (.inr hp))
    rw [h7.deriv, ← hΓ θ hθ'']
    have hf0 := (hfB θ hθ'').1
    have h8 : f θ ^ p = f θ ^ (p - 1) * f θ := by
      rcases hf0.eq_or_lt with h9 | h9
      · rw [← h9, Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
      · rw [← Real.rpow_add_one h9.ne', sub_add_cancel]
    rw [h8]
    field_simp
    ring
  have h1 := hach.intervalIntegrable_deriv
  have h2 := hach.integral_deriv_eq_sub
  have h3 : ∫ θ in (0:ℝ)..u, deriv (S * fun θ => f θ ^ p) θ =
      ∫ θ in (0:ℝ)..u, -(p * f θ ^ (p - 1) * φ θ - (p - 1) * σ θ * f θ ^ p) :=
    intervalIntegral.integral_congr_ae hder
  have h4 : IntervalIntegrable (fun θ => -(p * f θ ^ (p - 1) * φ θ - (p - 1) * σ θ * f θ ^ p))
      volume 0 u := h1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hder)
  refine ⟨by simpa only [Pi.neg_def, neg_neg] using h4.neg, ?_⟩
  rw [h3, intervalIntegral.integral_neg] at h2
  simp only [Pi.mul_apply] at h2
  linarith

/-- The power at the start and a dissipation D are paid by G if the chain rule
allows it at every point. -/
theorem power_descent (hT : 0 < T) (hp : 1 ≤ p) (hS : ∀ θ ∈ Ico 0 T, HasDerivAt S (-σ θ) θ)
    (hσ : ∀ θ ∈ Ico 0 T, 0 ≤ σ θ) (hpos : ∀ θ ∈ Ico 0 T, 0 < S θ) (h1 : S 0 = 1)
    (hlim : Tendsto S (𝓝[<] T) (𝓝 0)) (hφ : IntegrableOn φ (Ioo 0 T))
    (hf : ∀ θ ∈ Ico 0 T, S θ * f θ = ∫ t in θ..T, φ t) (hfB : ∀ θ ∈ Ico 0 T, f θ ∈ Icc 0 B)
    (hDm : Measurable D) (hGm : Measurable G) (hD : ∀ θ ∈ Ico 0 T, 0 ≤ D θ)
    (hG : ∀ θ ∈ Ico 0 T, 0 ≤ G θ) (hle : ∀ θ ∈ Ico 0 T,
      D θ + (p * f θ ^ (p - 1) * φ θ - (p - 1) * σ θ * f θ ^ p) ≤ G θ) :
    ENNReal.ofReal (f 0 ^ p) + ∫⁻ θ in Ioo 0 T, ENNReal.ofReal (D θ) ≤
      ∫⁻ θ in Ioo 0 T, ENNReal.ofReal (G θ) := by
  by_cases hfin : ∫⁻ θ in Ioo 0 T, ENNReal.ofReal (G θ) = ∞
  · rw [hfin]
    exact le_top
  have hGi : IntegrableOn G (Ioo 0 T) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ =>
      hG θ ⟨hθ.1.le, hθ.2⟩)]
    exact lt_top_iff_ne_top.mpr hfin
  have hB : 0 ≤ B := (hfB 0 ⟨le_rfl, hT⟩).1.trans (hfB 0 ⟨le_rfl, hT⟩).2
  have key (u : ℝ) (hu : u ∈ Ioo 0 T) :
      ENNReal.ofReal (f 0 ^ p) + ∫⁻ θ in Ioo 0 u, ENNReal.ofReal (D θ) ≤
        (∫⁻ θ in Ioo 0 T, ENNReal.ofReal (G θ)) + ENNReal.ofReal (S u * B ^ p) := by
    have hu' : u ∈ Ico 0 T := ⟨hu.1.le, hu.2⟩
    obtain ⟨hi, he⟩ := power_at hp hS hσ hpos hφ hf hfB hu
    have hsub : Ioo 0 u ⊆ Ioo 0 T := Ioo_subset_Ioo_right hu.2.le
    have hiu : IntegrableOn (fun θ => p * f θ ^ (p - 1) * φ θ - (p - 1) * σ θ * f θ ^ p) (Ioo 0 u) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mp hi
    have hGu := hGi.mono_set hsub
    have hd (θ : ℝ) (hθ : θ ∈ Ioo 0 u) := hle θ ⟨hθ.1.le, hθ.2.trans hu.2⟩
    have hd0 (θ : ℝ) (hθ : θ ∈ Ioo 0 u) := hD θ ⟨hθ.1.le, hθ.2.trans hu.2⟩
    have hDi : IntegrableOn D (Ioo 0 u) := by
      refine (hGu.sub hiu).mono' hDm.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => ?_)
      rw [Real.norm_of_nonneg (hd0 θ hθ)]
      have := hd θ hθ
      simp only [Pi.sub_apply]
      linarith
    have h2 : ∫ θ in Ioo 0 u, D θ ≤ (∫ θ in Ioo 0 u, G θ) - (f 0 ^ p - S u * f u ^ p) := by
      have h3 := setIntegral_mono_on hDi (hGu.sub hiu) measurableSet_Ioo fun θ hθ => by
        have := hd θ hθ
        simp only [Pi.sub_apply]
        linarith
      rw [integral_sub' hGu hiu, ← integral_Ioc_eq_integral_Ioo (f := fun θ =>
        p * f θ ^ (p - 1) * φ θ - (p - 1) * σ θ * f θ ^ p),
        ← intervalIntegral.integral_of_le hu.1.le, he, h1, one_mul] at h3
      exact h3
    have h4 : S u * f u ^ p ≤ S u * B ^ p := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hfB u hu').1 (hfB u hu').2 (by linarith)) (hpos u hu').le
    have h5 : ENNReal.ofReal (∫ θ in Ioo 0 u, D θ) = ∫⁻ θ in Ioo 0 u, ENNReal.ofReal (D θ) :=
      ofReal_integral_eq_lintegral_ofReal hDi (ae_restrict_of_forall_mem measurableSet_Ioo hd0)
    have h6 : ENNReal.ofReal (∫ θ in Ioo 0 u, G θ) = ∫⁻ θ in Ioo 0 u, ENNReal.ofReal (G θ) :=
      ofReal_integral_eq_lintegral_ofReal hGu (ae_restrict_of_forall_mem measurableSet_Ioo
        fun θ hθ => hG θ ⟨hθ.1.le, hθ.2.trans hu.2⟩)
    have h7 : 0 ≤ f 0 ^ p := Real.rpow_nonneg (hfB 0 ⟨le_rfl, hT⟩).1 p
    have h8 : 0 ≤ ∫ θ in Ioo 0 u, D θ := setIntegral_nonneg measurableSet_Ioo hd0
    have h9 : 0 ≤ ∫ θ in Ioo 0 u, G θ := setIntegral_nonneg measurableSet_Ioo
      fun θ hθ => hG θ ⟨hθ.1.le, hθ.2.trans hu.2⟩
    rw [← h5, ← ENNReal.ofReal_add h7 h8]
    refine (ENNReal.ofReal_le_ofReal (show _ ≤ (∫ θ in Ioo 0 u, G θ) + S u * B ^ p by
      linarith)).trans ?_
    rw [ENNReal.ofReal_add h9 (mul_nonneg (hpos u hu').le (Real.rpow_nonneg hB p)), h6]
    exact add_le_add (lintegral_mono_set hsub) le_rfl
  obtain ⟨u, hu, huT, hulim⟩ := exists_seq_strictMono_tendsto' hT
  have hU : Ioo 0 T = ⋃ n, Ioo 0 (u n) := by
    ext t
    simp only [mem_iUnion, mem_Ioo, exists_and_left]
    refine ⟨fun h => ⟨h.1, (hulim.eventually (lt_mem_nhds h.2)).exists⟩, fun h => ⟨h.1, ?_⟩⟩
    obtain ⟨n, hn⟩ := h.2
    exact hn.trans (huT n).2
  have hmono : Monotone fun n => Ioo 0 (u n) := fun m n h => Ioo_subset_Ioo_right (hu.monotone h)
  have h2 : Tendsto (fun n => ENNReal.ofReal (f 0 ^ p) + ∫⁻ θ in Ioo 0 (u n), ENNReal.ofReal (D θ))
      atTop (𝓝 (ENNReal.ofReal (f 0 ^ p) + ∫⁻ θ in Ioo 0 T, ENNReal.ofReal (D θ))) := by
    refine tendsto_const_nhds.add ?_
    rw [hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact tendsto_atTop_iSup fun m n h => lintegral_mono_set (hmono h)
  have h3 : Tendsto (fun n => (∫⁻ θ in Ioo 0 T, ENNReal.ofReal (G θ)) +
      ENNReal.ofReal (S (u n) * B ^ p)) atTop (𝓝 (∫⁻ θ in Ioo 0 T, ENNReal.ofReal (G θ))) := by
    have h4 : Tendsto (fun n => S (u n)) atTop (𝓝 0) := hlim.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hulim, .of_forall fun n => (huT n).2⟩)
    have h5 := ENNReal.tendsto_ofReal (h4.mul_const (B ^ p))
    rw [zero_mul, ENNReal.ofReal_zero] at h5
    simpa using tendsto_const_nhds.add h5
  exact le_of_tendsto_of_tendsto' h2 h3 fun n => key (u n) (huT n)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
