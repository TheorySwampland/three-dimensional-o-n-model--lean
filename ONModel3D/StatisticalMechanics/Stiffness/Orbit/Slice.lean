module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Cutoff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration over the planes `x 0 = s`. The slope of the smooth step below the
plane is an approximate unit mass at the plane `x 0 = 0`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open scoped ContDiff Topology

/-- The point of the plane at the height `s` with given tangential coordinates. -/
def planePoint (s : ℝ) (x : Fin 2 → ℝ) : Point 2 := Fin.insertNth (α := fun _ => ℝ) 0 s x

theorem planePoint_zero (s : ℝ) (x : Fin 2 → ℝ) : planePoint s x 0 = s :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) 0 s x

theorem planePoint_succ (s : ℝ) (x : Fin 2 → ℝ) (j : Fin 2) : planePoint s x j.succ = x j := by
  have h := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 s x j
  rwa [Fin.zero_succAbove] at h

theorem continuous_planePoint : Continuous fun p : ℝ × (Fin 2 → ℝ) => planePoint p.1 p.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [planePoint_zero]
    exact continuous_fst
  · simp only [planePoint_succ]
    exact (continuous_apply j).comp continuous_snd

theorem integral_slice {G : Point 2 → ℝ} (hG : Integrable G) :
    ∫ x, G x = ∫ s : ℝ, ∫ x : Fin 2 → ℝ, G (planePoint s x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  rw [← he.integral_comp' G]
  exact integral_prod _ ((he.integrable_comp_emb e.measurableEmbedding).mpr hG)

variable {H : Point 2 → ℝ}

/-- The restriction to a plane has compact support. -/
theorem compact_slice (hc : HasCompactSupport H) (s : ℝ) :
    HasCompactSupport fun x : Fin 2 → ℝ => H (planePoint s x) := by
  refine HasCompactSupport.intro (hc.isCompact.image
    (by fun_prop : Continuous fun y : Point 2 => fun j : Fin 2 => y j.succ)) fun x hx => ?_
  refine image_eq_zero_of_notMem_tsupport fun hn => hx ⟨_, hn, ?_⟩
  funext j
  exact planePoint_succ s x j

/-- The integral over a plane is continuous in the height. -/
theorem continuous_slice (hH : Continuous H) (hc : HasCompactSupport H) :
    Continuous fun s : ℝ => ∫ x : Fin 2 → ℝ, H (planePoint s x) := by
  let K : Set (Fin 2 → ℝ) := (fun y : Point 2 => fun j : Fin 2 => y j.succ) '' tsupport H
  have hK : IsCompact K := hc.isCompact.image (by fun_prop)
  have h0 (s : ℝ) (x : Fin 2 → ℝ) (hx : x ∉ K) : H (planePoint s x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hn => hx ⟨_, hn, ?_⟩
    funext j
    exact planePoint_succ s x j
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Fin 2 → ℝ)))
    (f := fun (s : ℝ) (x : Fin 2 → ℝ) => H (planePoint s x)) (hH.comp continuous_planePoint) hK
  refine h.congr fun s => ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 s x hx

variable {η : ℝ}

theorem deriv_below_nonpos (hη : 0 < η) (t : ℝ) : deriv (below η) t ≤ 0 := by
  have h : Antitone (below η) := fun s t hst => Real.smoothTransition.monotone (by
    have := div_le_div_of_nonneg_right (neg_le_neg hst) hη.le
    linarith)
  exact h.deriv_nonpos

theorem deriv_below_zero (hη : 0 < η) {t : ℝ} (ht : t ∉ Set.Ioc (-(3 * η)) 0) :
    deriv (below η) t = 0 := by
  rcases le_or_gt t (-(3 * η)) with h | h
  · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (1:ℝ)) ?_).trans (deriv_const t 1)
    filter_upwards [Iio_mem_nhds (show t < -(2 * η) by linarith)] with s hs
    exact below_one hη (le_of_lt hs)
  · have h' : 0 < t := by
      by_contra hn
      exact ht ⟨h, not_lt.mp hn⟩
    refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0:ℝ)) ?_).trans (deriv_const t 0)
    filter_upwards [Ioi_mem_nhds (show -η < t by linarith)] with s hs
    exact below_zero hη (le_of_lt hs)

theorem contDiff_deriv_below (η : ℝ) : ContDiff ℝ ∞ (deriv (below η)) :=
  (contDiff_infty_iff_deriv.mp (contDiff_below η)).2

theorem integral_deriv_below (hη : 0 < η) : ∫ t, -deriv (below η) t = 1 := by
  have hs : Function.support (fun t => -deriv (below η) t) ⊆ Set.Ioc (-(3 * η)) 0 := by
    intro t ht
    by_contra hn
    exact ht (by simp only [deriv_below_zero hη hn, neg_zero])
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs, intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (contDiff_below η).differentiable (by simp) x)
      ((contDiff_deriv_below η).continuous.intervalIntegrable _ _),
    below_zero hη (by linarith), below_one hη (by linarith)]
  norm_num

/-- The slope of the step tends to the unit mass of the plane. -/
theorem tendsto_unit_mass (hH : Continuous H) (hc : HasCompactSupport H) :
    Tendsto (fun η => ∫ x : Point 2, -deriv (below η) (x 0) * H x) (𝓝[>] 0)
      (𝓝 (∫ x : Fin 2 → ℝ, H (planePoint 0 x))) := by
  let Ψ (s : ℝ) := ∫ x : Fin 2 → ℝ, H (planePoint s x)
  have hΨ : Continuous Ψ := continuous_slice hH hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.mp hΨ.continuousAt (ε / 2) (by positivity)
  have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < δ / 3 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, h2] with η hη h3
  have hη : 0 < η := hη
  let w (t : ℝ) := -deriv (below η) t
  have hw : Continuous w := (contDiff_deriv_below η).continuous.neg
  have w0 (t : ℝ) : 0 ≤ w t := neg_nonneg.mpr (deriv_below_nonpos hη t)
  have wz (t : ℝ) (ht : t ∉ Set.Ioc (-(3 * η)) 0) : w t = 0 := by
    simp only [w, deriv_below_zero hη ht, neg_zero]
  have hwc : HasCompactSupport w := HasCompactSupport.intro (isCompact_Icc (a := -(3 * η)) (b := 0))
    fun t ht => wz t fun hn => ht (Set.Ioc_subset_Icc_self hn)
  have hint : Integrable (fun x : Point 2 => w (x 0) * H x) :=
    ((hw.comp (continuous_apply 0)).mul hH).integrable_of_hasCompactSupport hc.mul_left
  have e1 : ∫ x : Point 2, w (x 0) * H x = ∫ s, w s * Ψ s := by
    rw [integral_slice hint]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [planePoint_zero, integral_const_mul]
    rfl
  have i1 : Integrable (fun s => w s * Ψ s) :=
    (hw.mul hΨ).integrable_of_hasCompactSupport hwc.mul_right
  have i2 : Integrable w := hw.integrable_of_hasCompactSupport hwc
  have e2 : (∫ s, w s * Ψ s) - Ψ 0 = ∫ s, w s * (Ψ s - Ψ 0) := by
    simp only [mul_sub]
    rw [integral_sub i1 (i2.mul_const _), integral_mul_const, integral_deriv_below hη, one_mul]
  change dist (∫ x : Point 2, w (x 0) * H x) (Ψ 0) < ε
  rw [Real.dist_eq, e1, e2]
  have h4 : ‖∫ s, w s * (Ψ s - Ψ 0)‖ ≤ ∫ s, w s * (ε / 2) := by
    refine norm_integral_le_of_norm_le (i2.mul_const _) (.of_forall fun s => ?_)
    rw [norm_mul, Real.norm_of_nonneg (w0 s)]
    by_cases hs : s ∈ Set.Ioc (-(3 * η)) 0
    · refine mul_le_mul_of_nonneg_left (le_of_lt (h1 ?_)) (w0 s)
      rw [Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
      linarith [hs.1]
    · rw [wz s hs, zero_mul, zero_mul]
  rw [integral_mul_const, integral_deriv_below hη, one_mul] at h4
  exact h4.trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
