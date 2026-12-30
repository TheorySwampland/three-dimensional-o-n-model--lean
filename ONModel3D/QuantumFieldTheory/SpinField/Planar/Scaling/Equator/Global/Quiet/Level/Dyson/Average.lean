module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! Averaging a continuous path in real square space preserves closed
convex constraints, including almost everywhere bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson

open Filter MeasureTheory Real Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ → Lp ℝ 2 μ} {c : ℝ}

theorem integral_scale {K : Set (Lp ℝ 2 μ)} (hc : Convex ℝ K) (hd : IsClosed K)
    (hX : Continuous X) (hh : ∀ t, X t ∈ K) (a b : ℝ) :
    ∃ y ∈ K, (∫ t in a..b, X t) = (b-a) • y := by
  have aux (s t : ℝ) (hst : s < t) : ∃ y ∈ K, (∫ u in s..t, X u) = (t-s) • y := by
    have hn : volume (Ioc s t) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)).ne'
    have hf := measure_Ioc_lt_top (a := s) (b := t) (μ := volume)
    refine ⟨_,hc.set_average_mem hd hn hf.ne (.of_forall hh) (hX.intervalIntegrable s t).1,?_⟩
    rw [intervalIntegral.integral_of_le hst.le,← measure_smul_setAverage X hf.ne,volume_real_Ioc_of_le hst.le]
  rcases lt_trichotomy a b with h|rfl|h
  · exact aux a b h
  · exact ⟨_,hh a,by simp⟩
  · obtain ⟨y,hy,he⟩ := aux b a h
    exact ⟨y,hy,by rw [intervalIntegral.integral_symm,he,← neg_smul,neg_sub]⟩

private theorem bound_convex (μ : Measure Ω) (c : ℝ) :
    Convex ℝ {x : Lp ℝ 2 μ | ∀ᵐ ω ∂μ, |x ω| ≤ c} := by
  intro x hx y hy a b ha hb hab
  filter_upwards [hx,hy,Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y]
    with ω hx hy he he' he''
  rw [he,Pi.add_apply,he',he'',Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul,hab,one_mul])

private theorem bound_closed (μ : Measure Ω) (c : ℝ) :
    IsClosed {x : Lp ℝ 2 μ | ∀ᵐ ω ∂μ, |x ω| ≤ c} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨Y,hY,ht⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨j,-,hj⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hh : ∀ᵐ ω ∂μ, ∀ n, |Y (j n) ω| ≤ c := ae_all_iff.mpr fun n => hY _
  filter_upwards [hh,hj] with ω hb he
  exact le_of_tendsto' he.abs hb

theorem integral_ae_bound (hX : Continuous X) (hb : ∀ t, ∀ᵐ ω ∂μ, |X t ω| ≤ c) (a b : ℝ) :
    ∀ᵐ ω ∂μ, |(∫ t in a..b, X t) ω| ≤ |b-a| * c := by
  obtain ⟨y,hy,he⟩ := integral_scale (bound_convex μ c) (bound_closed μ c) hX hb a b
  rw [he]
  filter_upwards [hy,Lp.coeFn_smul (b-a) y] with ω hw hs
  rw [hs,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)

theorem norm_split {x y z : Lp ℝ 2 μ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ ω ∂μ, |x ω| ≤ a * |y ω| + b * |z ω|) :
    ‖x‖ ≤ a * ‖y‖ + b * ‖z‖ := by
  refine le_trans (b := ‖a • |y| + b • |z|‖) (Lp.norm_le_norm_of_ae_le ?_) ?_
  · filter_upwards [h,Lp.coeFn_add (a • |y|) (b • |z|),Lp.coeFn_smul a |y|,Lp.coeFn_smul b |z|,
      Lp.coeFn_abs y,Lp.coeFn_abs z] with ω hw he h₁ h₂ hy hz
    rw [Real.norm_eq_abs,Real.norm_eq_abs,he,Pi.add_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,hy,hz]
    exact hw.trans (le_abs_self _)
  · refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul,norm_smul,norm_abs_eq_norm,norm_abs_eq_norm,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson
