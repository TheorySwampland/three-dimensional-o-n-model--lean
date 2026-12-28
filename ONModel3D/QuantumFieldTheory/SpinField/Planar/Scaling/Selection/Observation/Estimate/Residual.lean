module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! Subtracting the reference pair commutes with the lattice difference
approximation to second order. All quantities in the residual use only
the original spin moments and sampled test values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory Filter
open Speed (spacing)
open Observation.Lattice (value value_eq)

def residual (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (p : RealTest)
    (i : Separate.Test) : ℝ :=
  let M := value ν a i.l i.f
  let N := value ν a (fun _ => 0) (fun _ : Fin 2 => p)
  transported ν a i.l i.f -
    i.n * M / (2 * N) * transported ν a (fun _ => 0) (fun _ : Fin 2 => p)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (i : Separate.Test)

private theorem subtracted {x y X Y c B C D e : ℝ}
    (hc : |c| ≤ B) (hx : |x - X| ≤ C * e) (hy : |y - Y| ≤ D * e) :
    |(x - c * y) - (X - c * Y)| ≤ (C + B * D) * e := by
  rw [show x - c * y - (X - c * Y) = (x - X) - c * (y - Y) by ring,
    add_mul, mul_assoc B]
  refine (abs_sub _ _).trans (add_le_add hx ?_)
  rw [abs_mul]
  exact mul_le_mul hc hy (abs_nonneg _) ((abs_nonneg _).trans hc)

include hν hS hp

theorem residual_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
      |relative i p (boxLaw hν S t) - residual ν (spacing t) p i| ≤ C * (spacing t).val ^ 2 := by
  obtain ⟨B, hB, hb⟩ := bounded_coefficient hν hS hp i
  obtain ⟨C, hC, hc⟩ := variation_error i.l i.f hν hS
  obtain ⟨D, hD, hd⟩ := variation_error (fun _ => 0) (fun _ : Fin 2 => p) hν hS
  refine ⟨C + B * D, by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with t ht ht₀
  have ha : (spacing t).val ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht₀)
  simp only [residual, value_eq _ _ hν hS, transported_eq _ _ _ hν]
  exact subtracted ht (hc t ha) (hd t ha)

/-- The absolute speed and the modulus of the original lattice residual
bound each other up to fixed factors and a quadratic mesh error. -/
theorem comparison :
    let G := fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))
    ∃ L U C : ℝ, 0 < L ∧ 0 < U ∧ 0 ≤ C ∧ ∀ᶠ t in atTop,
      L * |deriv G t| ≤ |residual ν (spacing t) p i| + C * (spacing t).val ^ 2 ∧
      |residual ν (spacing t) p i| ≤ U * |deriv G t| + C * (spacing t).val ^ 2 := by
  obtain ⟨L, U, hL, hU, hc⟩ := probe_comparable hν hS hp
  obtain ⟨C, hC, he⟩ := residual_error hν hS hp i
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  refine ⟨L ^ i.n, U ^ i.n, C, by positivity, by positivity, hC, ?_⟩
  filter_upwards [he, tendsto_spacing.eventually hc, eventually_pos hν hS hp]
    with t ht hc' hp'
  have hd := hasDerivAt_read hS hp' i
  rw [hd.deriv]
  have hu := abs_sub_abs_le_abs_sub (relative i p (boxLaw hν S t)) (residual ν (spacing t) p i)
  have hv := abs_sub_abs_le_abs_sub (residual ν (spacing t) p i) (relative i p (boxLaw hν S t))
  rw [abs_sub_comm (residual ν (spacing t) p i)] at hv
  have hl := sub_le_iff_le_add'.mp (hu.trans ht)
  have hr := sub_le_iff_le_add'.mp (hv.trans ht)
  rw [boxLaw, relative_law hS hp', abs_mul,
    abs_of_pos (pow_pos (mul_pos (z (spacing t)).property hp') _)] at hl hr
  exact ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hc'.1 _) (abs_nonneg _)).trans hl,
    hr.trans (add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hL.le.trans hc'.1) hc'.2 _) (abs_nonneg _)) le_rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
end
