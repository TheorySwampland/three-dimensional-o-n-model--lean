module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Relative entropy is lower semicontinuous in both vectors, and a vector
relative to which a separating vector has finite entropy is separating. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative

open Filter MeasureTheory Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped ENNReal InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {ψ Ω : H}

/-- A bound along approximating pairs of vectors holds in the limit. -/
theorem lower {ρ σ : ℕ → H} (hρ : Tendsto ρ atTop (𝓝 ψ)) (hσ : Tendsto σ atTop (𝓝 Ω))
    (hρ₁ : ∀ n, ‖ρ n‖ = 1) (hσ₁ : ∀ n, ‖σ n‖ = 1) (hψ : ‖ψ‖ = 1) (hΩ : ‖Ω‖ = 1) {C : ℝ}
    (hi : ∀ n, IntegrableOn (integrand (score M (expect (ρ n)) (expect (σ n)))) (Ioi 0))
    (hC : ∀ᶠ n in atTop, relative M (expect (ρ n)) (expect (σ n)) ≤ C) :
    IntegrableOn (integrand (score M (expect ψ) (expect Ω))) (Ioi 0) ∧
      relative M (expect ψ) (expect Ω) ≤ C := by
  let f := integrand (score M (expect ψ) (expect Ω))
  let g (n : ℕ) := integrand (score M (expect (ρ n)) (expect (σ n)))
  have hC₀ : 0 ≤ C := by
    obtain ⟨n,hn⟩ := hC.exists
    exact (relative_nonneg M (hρ₁ n) (hσ₁ n)).trans hn
  have hp (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      ENNReal.ofReal (f t) ≤ liminf (fun n => ENNReal.ofReal (g n t)) atTop := by
    have hy (y : ℝ) (hy : y < f t) :
        ENNReal.ofReal y ≤ liminf (fun n => ENNReal.ofReal (g n t)) atTop := by
      refine le_liminf_of_le (by isBoundedDefault) ?_
      have h₁ : y + 1/(1+t) < score M (expect ψ) (expect Ω) t := by
        change y < score M (expect ψ) (expect Ω) t - 1/(1+t) at hy
        linarith only [hy]
      obtain ⟨X,hX⟩ := exists_lt_of_lt_ciSup h₁
      rw [score_term] at hX
      have hl : Tendsto (fun n => 2 * (⟪ρ n, X.val (ρ n)⟫_ℂ).re -
          (t * ‖X.val (ρ n)‖ ^ 2 + ‖star X.val (σ n)‖ ^ 2)) atTop (𝓝 (2 * (⟪ψ, X.val ψ⟫_ℂ).re -
            (t * ‖X.val ψ‖ ^ 2 + ‖star X.val Ω‖ ^ 2))) := by
        have h₂ := (X.val.continuous.tendsto ψ).comp hρ
        have h₃ := ((star X.val).continuous.tendsto Ω).comp hσ
        exact (((Complex.continuous_re.tendsto _).comp (hρ.inner h₂)).const_mul 2).sub
          (((h₂.norm.pow 2).const_mul t).add (h₃.norm.pow 2))
      filter_upwards [hl.eventually_const_lt hX] with n hn
      refine ENNReal.ofReal_le_ofReal ?_
      have h₄ := le_ciSup (bounded M (ρ n) (σ n) ht) X
      rw [score_term] at h₄
      change y ≤ score M (expect (ρ n)) (expect (σ n)) t - 1/(1+t)
      have h₅ : 2 * (⟪ρ n, X.val (ρ n)⟫_ℂ).re - (t * ‖X.val (ρ n)‖ ^ 2 + ‖star X.val (σ n)‖ ^ 2) ≤
        score M (expect (ρ n)) (expect (σ n)) t := h₄
      linarith only [hn,h₅]
    exact le_of_tendsto ((ENNReal.continuous_ofReal.tendsto (f t)).mono_left
      (nhdsWithin_le_nhds (s := Iio (f t)))) (eventually_nhdsWithin_of_forall hy)
  have hF : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (f t) ≤ ENNReal.ofReal C := by
    refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall hp)).trans ?_
    refine (lintegral_liminf_le' fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le' (hC.mono fun n hn => ?_).frequently
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht => integrand_nonneg M (hρ₁ n) (hσ₁ n) ht)]
    exact ENNReal.ofReal_le_ofReal hn
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => integrand_nonneg M hψ hΩ ht
  have hint : IntegrableOn f (Ioi 0) := by
    refine ⟨measurable M ψ Ω,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn]
    exact hF.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint,?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hint hn
  rw [← he, ENNReal.ofReal_le_ofReal_iff hC₀] at hF
  exact hF

private theorem projection_mem {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (hK : ∀ Y ∈ M.commutant, ∀ x ∈ K, Y x ∈ K) : K.starProjection ∈ M := by
  rw [← VonNeumannAlgebra.commutant_commutant M]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY => ContinuousLinearMap.ext fun x => ?_
  change Y (K.starProjection x) = K.starProjection (Y x)
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hK Y hY _ (Submodule.starProjection_apply_mem _ _)) fun k hk => ?_
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  exact Submodule.starProjection_inner_eq_zero x _ (hK _ (star_mem hY) k hk)

/-- A finite relative entropy with respect to a vector forces that vector
to be separating. -/
theorem separating_of_finite (hc : Cyclic M.commutant Ω)
    (hi : IntegrableOn (integrand (score M (expect Ω) (expect ψ))) (Ioi 0)) :
    Cyclic M.commutant ψ := by
  let D : Submodule ℂ H := M.commutant.toStarSubalgebra.toSubalgebra.toSubmodule.map
    (ContinuousLinearMap.apply ℂ H ψ).toLinearMap
  let K := D.topologicalClosure
  have hD (Y : H →L[ℂ] H) (hY : Y ∈ M.commutant) : Y ψ ∈ D := ⟨Y,hY,rfl⟩
  have hK : ∀ Y ∈ M.commutant, ∀ x ∈ K, Y x ∈ K := fun Y hY x hx => by
    refine map_mem_closure Y.continuous hx fun y hy => ?_
    obtain ⟨Z,hZ,rfl⟩ := hy
    exact hD _ (mul_mem hY hZ)
  have : CompleteSpace K := D.isClosed_topologicalClosure.completeSpace_coe
  let q : H →L[ℂ] H := 1 - K.starProjection
  have hq : q ∈ M := sub_mem (one_mem M) (projection_mem hK)
  have hψ : q ψ = 0 := by
    have hm : ψ ∈ K := D.le_topologicalClosure (hD 1 (one_mem _))
    exact sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr hm).symm
  by_cases hΩ : q Ω = 0
  · have hz : ∀ x, q x = 0 := fun x => by
      refine congrFun (hc.equalizer q.continuous continuous_zero (funext fun Y => ?_)) x
      change q (Y.val Ω) = 0
      have hm := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp Y.property q hq) Ω
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hΩ, map_zero] at hm
      exact hm
    intro x
    have hx : x ∈ K := by
      have h₀ : K.starProjection x = x := (sub_eq_zero.mp (hz x)).symm
      rw [← h₀]
      exact Submodule.starProjection_apply_mem _ _
    refine closure_mono ?_ hx
    rintro _ ⟨Y,hY,rfl⟩
    exact ⟨⟨Y,hY⟩,rfl⟩
  · exfalso
    let a := ‖q Ω‖ ^ 2
    have ha : 0 < a := pow_pos (norm_pos_iff.mpr hΩ) 2
    have hr : (⟪Ω, q Ω⟫_ℂ).re = a := by
      have h₁ : ⟪K.starProjection Ω, q Ω⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        change starRingEnd ℂ ⟪Ω - K.starProjection Ω, K.starProjection Ω⟫_ℂ = 0
        rw [Submodule.starProjection_inner_eq_zero Ω _ (Submodule.starProjection_apply_mem _ _),
          map_zero]
      have h₂ : ⟪Ω, q Ω⟫_ℂ = ⟪q Ω, q Ω⟫_ℂ := by
        conv_rhs => rw [show q Ω = Ω - K.starProjection Ω from rfl]
        rw [inner_sub_left]
        change _ = ⟪Ω, q Ω⟫_ℂ - ⟪K.starProjection Ω, q Ω⟫_ℂ
        rw [h₁, sub_zero]
      rw [h₂]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hs : star q ψ = 0 := by
      have he : star q = q := by
        rw [star_sub, star_one, (isSelfAdjoint_starProjection K).star_eq]
      rw [he, hψ]
    have hb (t : ℝ) (ht : 0 < t) : a/t - 1/(1+t) ≤ integrand (score M (expect Ω) (expect ψ)) t := by
      refine sub_le_sub_right ?_ _
      refine le_ciSup_of_le (bounded M Ω ψ ht) ⟨((1/t : ℝ) : ℂ) • q,
        M.toStarSubalgebra.smul_mem hq _⟩ (le_of_eq ?_)
      rw [score_term]
      change _ = 2 * (⟪Ω, ((1/t : ℝ) : ℂ) • q Ω⟫_ℂ).re -
        (t * ‖((1/t : ℝ) : ℂ) • q Ω‖ ^ 2 + ‖star (((1/t : ℝ) : ℂ) • q) ψ‖ ^ 2)
      rw [star_smul, smul_apply, hs, smul_zero, norm_zero, inner_smul_right, Complex.re_ofReal_mul,
        hr, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
      change _ = 2 * (1/t * a) - (t * ((1/t)^2 * a) + 0 ^ 2)
      field_simp
      ring
    have hn : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 0 1) := by
      have h₁ : IntegrableOn (fun t => integrand (score M (expect Ω) (expect ψ)) t + 1) (Ioc 0 1) :=
        (hi.mono_set Ioc_subset_Ioi_self).add (integrableOn_const measure_Ioc_lt_top.ne)
      refine (h₁.const_mul a⁻¹).mono' measurable_inv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le), le_inv_mul_iff₀ ha]
      have h₂ := hb t ht.1
      have h₃ : 1/(1+t) ≤ 1 := (div_le_one (by linarith only [ht.1])).mpr (by linarith only [ht.1])
      rw [← div_eq_mul_inv]
      linarith only [h₂,h₃]
    have hz := intervalIntegrable_inv_iff.mp ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one).mpr hn)
    rcases hz with h₀ | h₀
    · exact zero_ne_one h₀
    · exact h₀ left_mem_uIcc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative
