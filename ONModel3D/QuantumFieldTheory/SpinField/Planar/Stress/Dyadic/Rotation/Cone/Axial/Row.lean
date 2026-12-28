module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Mean
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! A row of transverse Fourier coefficients. The angular variable
is rescaled by four to use the normalized quarter-turn measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

open Diagonal (Table wave norm_wave)
open Harmonic (angles)

variable {c : Table}

theorem wave_four (k : ℤ) (x : ℝ) : wave k (4*x) = Harmonic.wave (-k) x := by
  rw [wave, Harmonic.wave]
  congr 1
  push_cast
  ring

def row (c : Table) (n : ℤ) (x : ℝ) : ℂ :=
  ∑' k : ℤ, (c n k : ℂ) * Harmonic.wave (-k) x

def cost (c : Table) (n : ℤ) : ℝ := ∑' k : ℤ, ‖c n k‖

theorem cost_sum (hc : Summable (Function.uncurry c)) : Summable (cost c) :=
  hc.norm.prod

theorem row_cost (hc : Summable (Function.uncurry c)) (n : ℤ) (x : ℝ) :
    ‖row c n x‖ ≤ cost c n := by
  have hs : Summable (fun k => ‖(c n k : ℂ) * Harmonic.wave (-k) x‖) := by
    simp only [norm_mul, Harmonic.wave_norm, Complex.norm_real, mul_one]
    exact hc.norm.prod_factor n
  simpa only [row, cost, norm_mul, Harmonic.wave_norm, Complex.norm_real, mul_one] using
    norm_tsum_le_tsum_norm hs

theorem row_continuous (hc : Summable (Function.uncurry c)) (n : ℤ) : Continuous (row c n) := by
  unfold row
  refine continuous_tsum (u := fun k => ‖c n k‖)
    (fun k => continuous_const.mul (Harmonic.wave_continuous _)) (hc.norm.prod_factor n) ?_
  intro k x
  simp only [norm_mul, Harmonic.wave_norm, Complex.norm_real, mul_one, le_refl]

theorem integral_tsum {f : ℤ → ℝ → ℂ} {a : ℤ → ℝ} (ha : Summable a)
    (hf : ∀ j, Continuous (f j)) (hb : ∀ j x, ‖f j x‖ ≤ a j) :
    (∫ x, ∑' j, f j x ∂angles) = ∑' j, ∫ x, f j x ∂angles := by
  have hi (j) := Harmonic.integrable_angles (hf j)
  refine (integral_tsum_of_summable_integral_norm hi (ha.of_nonneg_of_le ?_ ?_)).symm
  · intro j
    exact integral_nonneg fun _ => norm_nonneg _
  intro j
  exact (integral_mono (hi j).norm (integrable_const _) (hb j)).trans_eq
    (by simp)

theorem row_moment (hc : Summable (Function.uncurry c)) (n j : ℤ) :
    (∫ x, Harmonic.wave j x * row c n x ∂angles) = (c n j : ℂ) := by
  let f (k : ℤ) (x : ℝ) := Harmonic.wave j x * ((c n k : ℂ) * Harmonic.wave (-k) x)
  have he (x) : Harmonic.wave j x * row c n x = ∑' k, f k x := by
    simp only [row, f, tsum_mul_left]
  have hf (k) : Continuous (f k) :=
    (Harmonic.wave_continuous j).mul (continuous_const.mul (Harmonic.wave_continuous (-k)))
  have hb (k x) : ‖f k x‖ ≤ ‖c n k‖ := by
    simp [f, Harmonic.wave_norm]
  simp_rw [he]
  rw [integral_tsum (a := fun k => ‖c n k‖) (hc.norm.prod_factor n) hf hb]
  have hp (k) : (∫ x, f k x ∂angles) = (c n k : ℂ) * (if j = k then 1 else 0) := by
    simp only [f, mul_left_comm (Harmonic.wave j _) (c n k : ℂ), integral_const_mul]
    rw [← Harmonic.coeff_wave j k, Harmonic.coeff]
  simp [hp]

theorem fourier_row (hc : Summable (Function.uncurry c)) (q x : ℝ) :
    Diagonal.fourier c q (4*x) = ∑' n, row c n x * wave n q := by
  rw [Diagonal.fourier, (Diagonal.summable_fourier hc q (4*x)).tsum_prod]
  refine tsum_congr fun n => ?_
  simp only [row, ← tsum_mul_right, wave_four]
  exact tsum_congr fun k => mul_right_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial
end
