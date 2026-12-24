module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! Two comparisons on an interval. A function multiplied by a weight which falls
from one to zero is bounded by the integral of a bound of the rate at which the
product falls, and the converse holds for nonnegative functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {T : ℝ} {S f S' f' φ : ℝ → ℝ}

private theorem lintegral_ofReal_eq {θ : ℝ} (hθ : 0 ≤ θ) (hθT : θ < T)
    (hi : IntegrableOn φ (Icc 0 θ)) (h0 : ∀ θ ∈ Ico 0 T, 0 ≤ φ θ) :
    ENNReal.ofReal (∫ t in (0:ℝ)..θ, φ t) = ∫⁻ t in Ioo 0 θ, ENNReal.ofReal (φ t) := by
  rw [intervalIntegral.integral_of_le hθ, integral_Ioc_eq_integral_Ioo]
  refine ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Icc_self) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => h0 t ⟨ht.1.le, ht.2.trans hθT⟩

/-- The value at the start is paid by the rate of the fall, if the product
vanishes at the end. -/
theorem ofReal_le_descent_of_tendsto (hT : 0 < T) (hS : ∀ θ ∈ Ico 0 T, HasDerivAt S (S' θ) θ)
    (hf : ∀ θ ∈ Ico 0 T, HasDerivAt f (f' θ) θ) (hφ : Measurable φ)
    (h0 : ∀ θ ∈ Ico 0 T, 0 ≤ φ θ) (hle : ∀ θ ∈ Ico 0 T, -(S' θ * f θ + S θ * f' θ) ≤ φ θ)
    (hlim : Tendsto (fun θ => S θ * f θ) (𝓝[<] T) (𝓝 0)) (h1 : S 0 = 1) :
    ENNReal.ofReal (f 0) ≤ ∫⁻ θ in Ioo 0 T, ENNReal.ofReal (φ θ) := by
  by_cases hfin : ∫⁻ θ in Ioo 0 T, ENNReal.ofReal (φ θ) = ∞
  · rw [hfin]
    exact le_top
  have hi : IntegrableOn φ (Ioo 0 T) := by
    refine ⟨hφ.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ =>
      h0 θ ⟨hθ.1.le, hθ.2⟩)]
    exact lt_top_iff_ne_top.mpr hfin
  have key (θ : ℝ) (hθ : θ ∈ Ioo 0 T) :
      f 0 ≤ (∫⁻ θ in Ioo 0 T, ENNReal.ofReal (φ θ)).toReal + S θ * f θ := by
    have hsub {t : ℝ} (ht : t ∈ Icc 0 θ) : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hθ.2⟩
    have hd (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivAt (fun t => -(S t * f t))
        (-(S' t * f t + S t * f' t)) t := ((hS t ht).mul (hf t ht)).neg
    have hiθ : IntegrableOn φ (Icc 0 θ) := (integrableOn_Icc_iff_integrableOn_Ioo).mpr
      (hi.mono_set (Ioo_subset_Ioo_right hθ.2.le))
    have h2 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hθ.1.le
      (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt) hiθ
      (fun t ht => hle t (hsub ⟨ht.1.le, ht.2.le⟩))
    have h3 : ∫ t in (0:ℝ)..θ, φ t ≤ (∫⁻ θ in Ioo 0 T, ENNReal.ofReal (φ θ)).toReal := by
      refine (ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_
      rw [lintegral_ofReal_eq hθ.1.le hθ.2 hiθ h0]
      exact lintegral_mono_set (Ioo_subset_Ioo_right hθ.2.le)
    rw [h1, one_mul] at h2
    linarith
  have h5 : f 0 ≤ (∫⁻ θ in Ioo 0 T, ENNReal.ofReal (φ θ)).toReal + 0 := by
    refine ge_of_tendsto (tendsto_const_nhds.add hlim) ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with θ hθ
    exact key θ hθ
  rw [add_zero] at h5
  exact (ENNReal.ofReal_le_ofReal h5).trans ENNReal.ofReal_toReal_le

/-- The rate of the fall is paid by the value at the start. -/
theorem descent_le_ofReal (hT : 0 < T) (hS : ∀ θ ∈ Ico 0 T, HasDerivAt S (S' θ) θ)
    (hf : ∀ θ ∈ Ico 0 T, HasDerivAt f (f' θ) θ)
    (h0 : ∀ θ ∈ Ico 0 T, 0 ≤ φ θ) (hle : ∀ θ ∈ Ico 0 T, -(S' θ * f θ + S θ * f' θ) = φ θ)
    (hS0 : ∀ θ ∈ Ico 0 T, 0 ≤ S θ) (hB : ∀ θ ∈ Ico 0 T, 0 ≤ f θ) (h1 : S 0 = 1) :
    ∫⁻ θ in Ioo 0 T, ENNReal.ofReal (φ θ) ≤ ENNReal.ofReal (f 0) := by
  have key (θ : ℝ) (hθ : θ ∈ Ioo 0 T) :
      ∫⁻ t in Ioo 0 θ, ENNReal.ofReal (φ t) ≤ ENNReal.ofReal (f 0) := by
    have hsub {t : ℝ} (ht : t ∈ Icc 0 θ) : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hθ.2⟩
    have hd (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivAt (fun t => -(S t * f t)) (φ t) t :=
      hle t ht ▸ ((hS t ht).mul (hf t ht)).neg
    have hc : ContinuousOn (fun t => -(S t * f t)) (Icc 0 θ) :=
      fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
    have hi : IntegrableOn φ (Ioc 0 θ) := intervalIntegral.integrableOn_deriv_of_nonneg hc
      (fun t ht => hd t (hsub ⟨ht.1.le, ht.2.le⟩)) fun t ht => h0 t (hsub ⟨ht.1.le, ht.2.le⟩)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1.le hc
      (fun t ht => hd t (hsub ⟨ht.1.le, ht.2.le⟩))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.1.le).mpr hi)
    rw [← lintegral_ofReal_eq hθ.1.le hθ.2 ((integrableOn_Icc_iff_integrableOn_Ioc).mpr hi) h0, h2]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := mul_nonneg (hS0 θ ⟨hθ.1.le, hθ.2⟩) (hB θ ⟨hθ.1.le, hθ.2⟩)
    simp only [h1]
    linarith
  obtain ⟨u, hu, huT, hlim⟩ := exists_seq_strictMono_tendsto' hT
  have hU : Ioo 0 T = ⋃ n, Ioo 0 (u n) := by
    ext t
    simp only [mem_iUnion, mem_Ioo, exists_and_left]
    refine ⟨fun h => ⟨h.1, (hlim.eventually (lt_mem_nhds h.2)).exists⟩, fun h => ⟨h.1, ?_⟩⟩
    obtain ⟨n, hn⟩ := h.2
    exact hn.trans (huT n).2
  rw [hU, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun m n h =>
    Ioo_subset_Ioo_right (hu.monotone h))]
  exact iSup_le fun n => key (u n) (huT n)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
