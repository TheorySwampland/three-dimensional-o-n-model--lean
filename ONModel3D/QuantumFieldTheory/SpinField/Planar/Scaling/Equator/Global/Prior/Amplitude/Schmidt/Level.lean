module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Layer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mean-square cost of the cut-off, integrated over the level

The loss is supported where the product exceeds the level. Its integral
over all levels above `V` is the positive part of the logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open MeasureTheory Set Real

section Level

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {w h : Ω → ℝ} {M V U : ℝ}

def excess (m : Measure Ω) (w h : Ω → ℝ) (u : ℝ) : ℝ :=
  ∫ z, w z * (if exp u < h z then h z else 0) ∂m

theorem excess_measurable (hw : Measurable w) (hh : Measurable h) :
    Measurable fun z : ℝ × Ω => w z.2 * (if exp z.1 < h z.2 then h z.2 else 0) :=
  (hw.comp measurable_snd).mul (Measurable.ite
    (measurableSet_lt (measurable_exp.comp measurable_fst) (hh.comp measurable_snd))
    (hh.comp measurable_snd) measurable_const)

omit [MeasurableSpace Ω] in
theorem excess_bound (hw : ∀ z, 0 ≤ w z) (hh : ∀ z, 0 ≤ h z) (hM : ∀ z, w z * h z ≤ M)
    (u : ℝ) (z : Ω) : |w z * (if exp u < h z then h z else 0)| ≤ M := by
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (hw z) (hh z))]
    exact hM z
  rw [mul_zero,abs_zero]
  exact (mul_nonneg (hw z) (hh z)).trans (hM z)

theorem excess_integrable (hw : Measurable w) (hh : Measurable h) (hw' : ∀ z, 0 ≤ w z)
    (hh' : ∀ z, 0 ≤ h z) (hM : ∀ z, w z * h z ≤ M) (V U : ℝ) :
    Integrable (fun z : ℝ × Ω => w z.2 * (if exp z.1 < h z.2 then h z.2 else 0))
      ((volume.restrict (Ioc V U)).prod m) :=
  integrable_bounded (excess_measurable hw hh) fun z => excess_bound hw' hh' hM z.1 z.2

theorem level_le (V U : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ u in Ioc V U, x * (if exp u < y then y else 0) ≤ x * y * max 0 (log y - V) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  have he : (fun u => x * (if exp u < y then y else 0)) = (Iio (log y)).indicator fun _ => x*y := by
    ext u
    by_cases hu : exp u < y
    · simp [hu,(lt_log_iff_exp_lt hy).mpr hu]
    simp [hu,mt (lt_log_iff_exp_lt hy).mp hu]
  rw [he,setIntegral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hx hy.le)
  have hs : Ioc V U ∩ Iio (log y) ⊆ Ioo V (max V (log y)) := fun u hu =>
    ⟨hu.1.1,hu.2.trans_le (le_max_right _ _)⟩
  refine (measureReal_mono hs measure_Ioo_lt_top.ne).trans ?_
  rw [Real.volume_real_Ioo_of_le (le_max_left _ _),← max_sub_sub_right,sub_self]

theorem excess_interval (hw : Measurable w) (hh : Measurable h) (hw' : ∀ z, 0 ≤ w z)
    (hh' : ∀ z, 0 ≤ h z) (hM : ∀ z, w z * h z ≤ M) (hV : V ≤ U) :
    IntervalIntegrable (excess m w h) volume V U :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hV).mpr
    (excess_integrable hw hh hw' hh' hM V U).integral_prod_left

theorem excess_total (hw : Measurable w) (hh : Measurable h) (hw' : ∀ z, 0 ≤ w z)
    (hh' : ∀ z, 0 ≤ h z) (hM : ∀ z, w z * h z ≤ M) (hV : V ≤ U)
    (hi : Integrable (fun z => w z * h z * max 0 (log (h z) - V)) m) :
    ∫ u in V..U, excess m w h u ≤ ∫ z, w z * h z * max 0 (log (h z) - V) ∂m := by
  have he := excess_integrable (m := m) hw hh hw' hh' hM V U
  rw [intervalIntegral.integral_of_le hV]
  simp only [excess]
  rw [integral_integral_swap (f := fun (u : ℝ) (z : Ω) => w z * (if exp u < h z then h z else 0)) he]
  exact integral_mono he.integral_prod_right hi fun z => level_le V U (hw' z) (hh' z)

end Level

section Loss

variable {T Z : Type*} [MeasurableSpace T] [MeasurableSpace Z] {τ : Measure T}
  [IsProbabilityMeasure τ] {ρ : Measure Z} [IsFiniteMeasure ρ] {H : T × Z → ℝ} {L : ℝ}

omit [MeasurableSpace Z] in
theorem average_bound (h0 : ∀ z, 0 ≤ H z) (hL : ∀ z, H z ≤ L) (z : Z) :
    0 ≤ ∫ t, H (t,z) ∂τ ∧ ∫ t, H (t,z) ∂τ ≤ L := by
  refine ⟨integral_nonneg fun _ => h0 _,?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := τ) (f := fun t => H (t,z)) (C := L)
    (.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 _)]; exact hL _)
  simpa using (le_abs_self _).trans h

/-- The square of the loss is paid by the actual joint law on the event
where the product is above the level. -/
theorem loss_le (hH : Measurable H) (h0 : ∀ z, 0 ≤ H z) (hL : ∀ z, H z ≤ L) (u : ℝ) :
    Integrable (fun z => ((∫ t, H (t,z) ∂τ) - ∫ t, cut u (H (t,z)) ∂τ)^2) ρ ∧
    ∫ z, ((∫ t, H (t,z) ∂τ) - ∫ t, cut u (H (t,z)) ∂τ)^2 ∂ρ ≤
      excess (τ.prod ρ) (fun z => ∫ t, H (t,z.2) ∂τ) H u := by
  let ψ : Z → ℝ := fun z => ∫ t, H (t,z) ∂τ
  have hψ : Measurable ψ := hH.stronglyMeasurable.integral_prod_left'.measurable
  have hc : Measurable fun z => cut u (H z) := (measurable_cut u).comp hH
  have hφ : Measurable fun z => ∫ t, cut u (H (t,z)) ∂τ :=
    hc.stronglyMeasurable.integral_prod_left'.measurable
  have hb := average_bound (τ := τ) h0 hL
  have hb' := average_bound (τ := τ) (H := fun z => cut u (H z)) (fun z => cut_nonneg (h0 z))
    (fun z => cut_le.trans (hL z))
  have hiH (z : Z) : Integrable (fun t => H (t,z)) τ :=
    integrable_bounded (hH.comp measurable_prodMk_right) fun t => by
      rw [abs_of_nonneg (h0 _)]; exact hL _
  have hic (z : Z) : Integrable (fun t => cut u (H (t,z))) τ :=
    integrable_bounded (hc.comp measurable_prodMk_right) fun t => by
      rw [abs_of_nonneg (cut_nonneg (h0 _))]; exact cut_le.trans (hL _)
  have hle (z : Z) : ∫ t, cut u (H (t,z)) ∂τ ≤ ψ z :=
    integral_mono (hic z) (hiH z) fun t => cut_le
  have hw : Measurable fun z : T × Z => ψ z.2 * (if exp u < H z then H z else 0) :=
    (hψ.comp measurable_snd).mul (Measurable.ite (measurableSet_lt measurable_const hH) hH
      measurable_const)
  have hwb (z : T × Z) : |ψ z.2 * (if exp u < H z then H z else 0)| ≤ L * L :=
    excess_bound (w := fun z : T × Z => ψ z.2) (fun z => (hb z.2).1) h0
      (fun z => mul_le_mul (hb z.2).2 (hL z) (h0 z) ((h0 z).trans (hL z))) u z
  have hi : Integrable (fun z : T × Z => ψ z.2 * (if exp u < H z then H z else 0)) (τ.prod ρ) :=
    integrable_bounded hw hwb
  have hs : Integrable (fun z => (ψ z - ∫ t, cut u (H (t,z)) ∂τ)^2) ρ := by
    refine integrable_bounded (L := L^2) ((hψ.sub hφ).pow_const 2) fun z => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hle z)) (by linarith only [(hb z).2,(hb' z).1]) 2
  refine ⟨hs,?_⟩
  change _ ≤ ∫ z : T × Z, ψ z.2 * (if exp u < H z then H z else 0) ∂(τ.prod ρ)
  rw [integral_prod_symm _ hi]
  refine integral_mono hs hi.integral_prod_right fun z => ?_
  have hd : ψ z - ∫ t, cut u (H (t,z)) ∂τ ≤ ∫ t, (if exp u < H (t,z) then H (t,z) else 0) ∂τ := by
    rw [← integral_sub (hiH z) (hic z)]
    refine integral_mono ((hiH z).sub (hic z)) ?_ fun t => cut_defect (h0 (t,z))
    refine integrable_bounded (L := L) (Measurable.ite (measurableSet_lt measurable_const
      (hH.comp measurable_prodMk_right)) (hH.comp measurable_prodMk_right) measurable_const)
      fun t => ?_
    split_ifs
    · rw [abs_of_nonneg (h0 _)]
      exact hL _
    rw [abs_zero]
    exact (h0 (t,z)).trans (hL _)
  change (ψ z - _)^2 ≤ ∫ t, ψ z * _ ∂τ
  rw [integral_const_mul,sq]
  exact mul_le_mul (sub_le_self _ (hb' z).1) hd (sub_nonneg.mpr (hle z)) (hb z).1

end Loss

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
