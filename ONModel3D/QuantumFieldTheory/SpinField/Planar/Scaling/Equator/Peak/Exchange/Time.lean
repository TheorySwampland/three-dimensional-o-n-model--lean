module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Normalize
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Read the time derivative on a single actual chart. The fixed
curvature cutoffs allow Fubini on a compact rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Function Filter Real Set MeasureTheory

def Joint (x : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (uncurry F) (Icc (0 : ℝ) 1 ×ˢ band x)

variable {x : ℝ} {F H : ℝ → ℝ → ℝ}

theorem Joint.section_time (h : Joint x F) {s : ℝ} (hs : s ∈ band x) :
    ContinuousOn (fun t => F t s) (Icc (0 : ℝ) 1) :=
  ContinuousOn.comp h (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht, hs⟩)

theorem Joint.section_curvature (h : Joint x F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (F t) (band x) := by
  have hc : Continuous (fun s : ℝ => (t, s)) := continuous_const.prodMk continuous_id
  have hm : MapsTo (fun s => (t, s)) (band x) (Icc (0 : ℝ) 1 ×ˢ band x) :=
    fun _ hs => ⟨ht, hs⟩
  unfold Joint at h
  have he := h.comp hc.continuousOn hm
  exact he

theorem reading_band (w : Cutoff) (x : ℝ) (f : ℝ → ℝ) :
    w.reading x f = π ^ 2 * ∫ s in band x, weighted w x f s := by
  rw [reading]
  congr 1
  have hs (s : ℝ) (hn : weighted w x f s ≠ 0) := mask_support w (left_ne_zero_of_mul hn)
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun s ht =>
    by_contra fun h => ht ((exp_pos (-x)).trans_le (hs s h).1))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun s ht =>
      by_contra fun h => ht (hs s h))).symm

theorem Joint.product (h : Joint x F) (w : Cutoff) :
    Integrable (uncurry fun t => weighted w x (F t))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (band x))) := by
  rw [Measure.prod_restrict, ← IntegrableOn]
  have hc : ContinuousOn (uncurry fun t => weighted w x (F t))
      (Icc (0 : ℝ) 1 ×ˢ band x) :=
    ((mask_smooth w x).continuous.comp continuous_snd).continuousOn.mul
      (ContinuousOn.mul h (continuous_snd.continuousOn.rpow_const fun _ hs =>
        Or.inl ((exp_pos _).trans_le hs.2.1).ne'))
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)

theorem Joint.integrable (h : Joint x F) (w : Cutoff) :
    IntegrableOn (fun t => w.reading x (F t)) (Ioc (0 : ℝ) 1) := by
  simp_rw [reading_band]
  exact (h.product w).integral_prod_left.const_mul _

/-- A negative time derivative contributes the value at time zero
minus the value at time one on this same chart. -/
theorem Joint.endpoints (h : Joint x F) (w : Cutoff)
    (hH : ∀ s ∈ band x, ContinuousOn (fun t => H t s) (Icc (0 : ℝ) 1))
    (hd : ∀ s ∈ band x, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u => -H u s) (F t s) t) :
    w.average x F = w.reading x (fun s => H 0 s - H 1 s) := by
  have he (s : ℝ) (hs : s ∈ band x) :
      (∫ t in Ioc (0 : ℝ) 1, F t s) = H 0 s - H 1 s := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hH _ hs).neg
        (hd _ hs) ((h.section_time hs).intervalIntegrable_of_Icc zero_le_one)]
    simp [sub_eq_add_neg, add_comm]
  unfold Cutoff.average
  simp_rw [reading_band]
  rw [integral_const_mul, integral_integral_swap (h.product w)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only [weighted, density]
  rw [integral_const_mul, integral_mul_const, he s hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
