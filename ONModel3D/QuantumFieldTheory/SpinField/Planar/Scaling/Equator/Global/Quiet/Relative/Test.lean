module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The instantaneous signed error separates into a time test
and a radius-ratio coefficient. Only the time factor requires
the bound on all signed interval readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

open Real Set MeasureTheory Filter
open UniqueCFT.Geometry (Observed)
open Potential (cutoff cutoff_smooth cutoff_range)
open Loop.Probe

def coefficient (a κ : ℝ) := 2*π*(κ+1)*cos a

variable {T B a : ℝ} {n : ℕ} {ρ : ProbabilityMeasure ℝ} {f : ℝ × ℝ → ℝ} {Z L : ℝ → ℝ}

private theorem coefficient_bound (a : ℝ) (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) :
    Integrable (coefficient a) ρ.toMeasure ∧ |∫ κ, coefficient a κ ∂ρ.toMeasure| ≤ 6*π := by
  have hm : Measurable (coefficient a) :=
    ((measurable_id'.add_const _).const_mul _).mul_const _
  have h : ∀ᵐ κ ∂ρ.toMeasure, ‖coefficient a κ‖ ≤ 6*π := by
    filter_upwards [hρ] with κ hκ
    have h₀ : 0 < κ := zero_lt_one.trans hκ.1
    have hk : 0 ≤ 2*π*(κ+1) := by positivity
    rw [Real.norm_eq_abs,coefficient,abs_mul,abs_of_nonneg hk]
    exact (mul_le_of_le_one_right hk (abs_cos_le_one _)).trans
      (by linarith only [mul_le_mul_of_nonneg_left hκ.2.le pi_pos.le])
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable _ h,?_⟩
  rw [← Real.norm_eq_abs]
  simpa only [integral_const,probReal_univ,one_smul] using
    norm_integral_le_of_norm_le (integrable_const (6*π)) h

theorem control (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    (hT : 0 < T) (hf : Observed (product ρ T) f)
    (hz : IntervalIntegrable Z volume 0 T) (hl : IntervalIntegrable L volume 0 T)
    (hb : ∀ u ∈ Ioc 0 T, |∫ t in u..T, Z t| ≤ B)
    (h : ∀ z ∈ Icc 0 T ×ˢ Ioo (1:ℝ) 2, |f z + coefficient a z.2 * Z z.1| ≤ L z.1)
    (n : ℕ) :
    |mean ρ T n f| ≤ (∫ t in (0:ℝ)..T, L t) + B * variation T n * (6*π) := by
  let g (t : ℝ) := cutoff T n t * Z t
  let A (z : ℝ × ℝ) := g z.1 * coefficient a z.2
  let F (z : ℝ × ℝ) := cutoff T n z.1 * f z
  have hg : IntervalIntegrable g volume 0 T :=
    hz.continuousOn_mul (cutoff_smooth T n).continuous.continuousOn
  obtain ⟨hc,hc'⟩ := coefficient_bound a hρ
  have hi : Integrable A (product ρ T) := hg.1.mul_prod hc
  have he : (∫ z, A z ∂product ρ T) =
      (∫ t in (0:ℝ)..T, g t) * (∫ κ, coefficient a κ ∂ρ.toMeasure) := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact integral_prod_mul g (coefficient a)
  have hk : |∫ z, A z ∂product ρ T| ≤ B * variation T n * (6*π) := by
    rw [he,abs_mul]
    have hh := cutoff_bound hT.le hz hb n
    exact mul_le_mul hh hc' (abs_nonneg _) ((abs_nonneg _).trans hh)
  have hF : Integrable F (product ρ T) := weighted hf n
  have hL : Integrable (fun z => L z.1) (product ρ T) := hl.1.comp_fst _
  have hsum : |mean ρ T n f + ∫ z, A z ∂product ρ T| ≤ ∫ t in (0:ℝ)..T, L t := by
    have h₀ : (∫ z, L z.1 ∂product ρ T) = ∫ t in (0:ℝ)..T, L t := by
      rw [product,integral_fun_fst L,probReal_univ,one_smul,
        intervalIntegral.integral_of_le hT.le]
    change |(∫ z, F z ∂product ρ T) + ∫ z, A z ∂product ρ T| ≤ _
    rw [← integral_add hF hi,← h₀,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hL ?_
    filter_upwards [supports hρ T] with z hz'
    have hh : F z + A z = cutoff T n z.1 * (f z + coefficient a z.2 * Z z.1) := by
      unfold F A g
      rw [mul_add,mul_assoc,mul_comm (Z z.1)]
    rw [hh,Real.norm_eq_abs,abs_mul,abs_of_nonneg (cutoff_range T n z.1).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_range T n z.1).2).trans (h z hz')
  rw [abs_le] at hk hsum ⊢
  constructor <;> linarith only [hk.1,hk.2,hsum.1,hsum.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative
end
