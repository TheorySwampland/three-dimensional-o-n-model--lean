module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Product
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A cut-off which splits as an integral of products

The cut-off keeps a value `h` below `exp u` and replaces larger values by
`exp (2u) / h`. In the variable `log h - u` it is the exponential of minus
the absolute value, so an exact layer formula replaces Fourier inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open MeasureTheory Set Matrix Real

def cut (u h : ℝ) : ℝ := min h (exp (2*u) / h)

def step (c s : ℝ) : ℝ := if s < c^2 then c⁻¹ else 0

variable {u h c p : ℝ}

theorem cut_nonneg (hh : 0 ≤ h) : 0 ≤ cut u h := le_min hh (by positivity)

theorem cut_le : cut u h ≤ h := min_le_left _ _

theorem cut_defect (hh : 0 ≤ h) : h - cut u h ≤ if exp u < h then h else 0 := by
  split_ifs with hu
  · linarith only [cut_nonneg (u := u) hh]
  rcases hh.eq_or_lt with rfl | hh
  · simp [cut]
  have he : exp (2*u) = exp u * exp u := by rw [← exp_add]; ring_nf
  have hc : cut u h = h := min_eq_left (by
    rw [le_div_iff₀ hh,he]
    exact mul_le_mul (not_lt.mp hu) (not_lt.mp hu) hh.le (exp_pos u).le)
  rw [hc,sub_self]

theorem measurable_cut (u : ℝ) : Measurable (cut u) :=
  measurable_id.min (measurable_const.div measurable_id)

theorem measurable_step : Measurable fun z : ℝ × ℝ => step z.1 z.2 :=
  Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.pow_const 2))
    measurable_fst.inv measurable_const

theorem step_square (c : ℝ) :
    ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (step c s ^ 2) ≤ 1 := by
  have he : (fun s => ENNReal.ofReal (step c s ^ 2)) =
      (Iio (c^2)).indicator fun _ => ENNReal.ofReal (c⁻¹^2) := by
    ext s
    by_cases hs : s < c^2
    · simp [step,hs]
    simp [step,hs]
  rw [he,lintegral_indicator measurableSet_Iio,setLIntegral_const,
    Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sq_nonneg _),sub_zero,← mul_pow]
  refine ENNReal.ofReal_le_one.mpr ?_
  by_cases hc : c = 0
  · simp [hc]
  rw [inv_mul_cancel₀ hc,one_pow]

theorem step_product (p c : ℝ) :
    ∫ s in Ioi (0:ℝ), step p s * step c s = min (p^2) (c^2) * (p⁻¹ * c⁻¹) := by
  have he : (fun s => step p s * step c s) =
      (Iio (min (p^2) (c^2))).indicator fun _ => p⁻¹ * c⁻¹ := by
    ext s
    by_cases hs : s < p^2
    · by_cases hc : s < c^2
      · simp [step,hs,hc]
      simp [step,hs,hc]
    simp [step,hs]
  rw [he,setIntegral_indicator measurableSet_Iio,setIntegral_const,Ioi_inter_Iio,
    Real.volume_real_Ioo_of_le (le_min (sq_nonneg p) (sq_nonneg c)),sub_zero,smul_eq_mul]

theorem cut_formula {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    exp u * ∫ s in Ioi (0:ℝ), step (a * exp (-u)) s * step b⁻¹ s = cut u (a * b) := by
  rw [step_product,inv_inv]
  rcases ha.eq_or_lt with rfl | ha
  · simp [cut]
  rcases hb.eq_or_lt with rfl | hb
  · simp [cut]
  have he := exp_pos (-u)
  rw [min_mul_of_nonneg _ _ (by positivity),mul_min_of_nonneg _ _ (exp_pos u).le,cut]
  have hu : exp (2*u) = exp u * exp u := by rw [← exp_add]; ring_nf
  congr 1
  · rw [exp_neg]
    field_simp
  rw [hu,exp_neg]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
