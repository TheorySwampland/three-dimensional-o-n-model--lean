module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Split

/-! Interpolation for a smoothing detail at a relative scale `x`. The
amount of cancellation can increase with the required moment and
the order of the spatial difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth

open MeasureTheory Finset
open scoped ENNReal
open QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p P k : ℕ}

def cost (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℕ} (hp : 0 < p) :
    Seminorm ℝ C(Ω, ℝ) :=
  Seminorm.of (fun f => lpNorm (f : Ω → ℝ) (p : ℝ≥0∞) μ)
    (fun f _ => lpNorm_add_le
      (f.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)) (by exact_mod_cast hp))
    (fun c f => lpNorm_const_smul c (f : Ω → ℝ) μ)

theorem cost_mono {hp : 0 < p} {hP : 0 < P} (hle : p ≤ P) (F : C(Ω, ℝ)) :
    cost μ hp F ≤ cost μ hP F := by
  have hf : MemLp F (P:ℝ≥0∞) μ :=
    F.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hle : (p : ℝ≥0∞) ≤ P))

theorem cost_eq (hp : 0 < p) (F : C(Ω, ℝ)) :
    cost μ hp F = (∫ ω, |F ω| ^ p ∂μ)^((p:ℝ)⁻¹) := by
  change lpNorm (F : Ω → ℝ) (p:ℝ≥0∞) μ = _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
    F.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, Real.norm_eq_abs, Real.rpow_natCast]

theorem cost_pow (hp : 0 < p) (F : C(Ω, ℝ)) :
    cost μ hp F ^ p = ∫ ω, |F ω| ^ p ∂μ := by
  rw [cost_eq]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hp.ne'

theorem cost_one (F : C(Ω, ℝ)) :
    cost μ Nat.one_pos F = ∫ ω, |F ω| ∂μ := by
  simpa only [pow_one] using cost_pow (μ := μ) Nat.one_pos F

def order (p k : ℕ) := (k+p) * (4*p)

theorem order_pos (hp : 0 < p) (k : ℕ) : 0 < order p k := by
  unfold order
  positivity

theorem interpolate {hp : 0 < p} {hP : 0 < P} (hle : 2*p ≤ P) {F : C(Ω, ℝ)}
    {A x : ℝ} (hA : 0 ≤ A) (hx : 0 < x) (hx' : x ≤ 1)
    (hl : cost μ Nat.one_pos F ≤ A * x^(order p k))
    (hh : cost μ hP F ≤ A * (x⁻¹)^k) :
    cost μ hp F ≤ 2 * A * x := by
  have hd : 0 < 2*p := by positivity
  have h₁ : (∫ ω, |F ω| ∂μ) ≤ A * (x^(k+p))^(4*p) := by
    rw [← cost_one, ← pow_mul]
    exact hl
  have h₂ : (∫ ω, |F ω|^(2*p) ∂μ) ≤ (A * ((x^(k+p))⁻¹)^2)^(2*p) := by
    rw [← cost_pow hd]
    refine pow_le_pow_left₀ (apply_nonneg (cost μ hd) _)
      (((cost_mono (hp := hd) hle F).trans hh).trans ?_) _
    rw [← inv_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_inv₀ hx).mpr hx') (by omega)) hA
  have hi := Interpolate.interpolate hp hA (pow_pos hx _) (pow_le_one₀ hx.le hx')
    F.continuous.abs (fun x => abs_nonneg _) h₁ h₂
  refine le_of_pow_le_pow_left₀ hp.ne' (by positivity) ?_
  rw [cost_pow, mul_pow, mul_pow]
  refine hi.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (pow_le_pow_of_le_one hx.le hx' (Nat.le_add_left ..)) (by positivity) (by positivity))
  exact le_self_pow₀ (by norm_num) hp.ne'

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth
end
