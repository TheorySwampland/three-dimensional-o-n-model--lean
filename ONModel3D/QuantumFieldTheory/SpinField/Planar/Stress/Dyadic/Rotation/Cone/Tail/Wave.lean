module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Fourier series on a half-plane

Exponential summability at height s gives a common majorant on the
whole closed half-plane up to s. A vertical translation amounts to
an exponential weight on the coefficients.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail

open Complex MeasureTheory Filter Metric Set
open scoped Topology ComplexOrder ENNReal


def wave (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, a n * exp (-(n:ℂ) * z * I)

def tilt (a : ℕ → ℂ) (s : ℝ) (n : ℕ) := a n * exp ((n:ℂ) * s)

variable {a : ℕ → ℂ} {s : ℝ}

@[simp] theorem tilt_zero (a : ℕ → ℂ) : tilt a 0 = a := by
  funext n
  simp [tilt]

theorem tilt_add (a : ℕ → ℂ) (s t : ℝ) :
    tilt (tilt a s) t = tilt a (s+t) := by
  funext n
  simp only [tilt, ofReal_add, mul_add, exp_add, mul_assoc]

theorem tilt_pos (hp : ∀ n, 0 ≤ a n) (s : ℝ) (n : ℕ) :
    0 ≤ tilt a s n := by
  rw [tilt, ← ofReal_natCast, ← ofReal_mul, ← ofReal_exp]
  exact mul_nonneg (hp n) (Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le,rfl⟩)

theorem norm_tilt (a : ℕ → ℂ) (s : ℝ) (n : ℕ) :
    ‖tilt a s n‖ = ‖a n‖ * Real.exp ((n:ℝ) * s) := by
  simp [tilt, Complex.norm_exp]

theorem norm_term (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ‖a n * exp (-(n:ℂ) * z * I)‖ = ‖a n‖ * Real.exp ((n:ℝ)*z.im) := by
  simp [Complex.norm_exp]

theorem wave_tilt (a : ℕ → ℂ) (s : ℝ) (z : ℂ) :
    wave (tilt a s) z = wave a (z + (s:ℂ) * I) := by
  refine tsum_congr fun n => ?_
  rw [tilt, mul_assoc, ← exp_add]
  congr 2
  linear_combination (n:ℂ) * s * I_mul_I

theorem term_bound (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z.im ≤ s) :
    ‖a n * exp (-(n:ℂ) * z * I)‖ ≤ ‖tilt a s n‖ := by
  rw [norm_term, norm_tilt]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n))) (norm_nonneg _)

theorem wave_continuous (ha : Summable (tilt a s)) :
    ContinuousOn (wave a) {z : ℂ | z.im ≤ s} :=
  continuousOn_tsum (f := fun n (z : ℂ) => a n * exp (-(n:ℂ) * z * I))
    (fun _ => by fun_prop) ha.norm (fun n _ hz => term_bound a n hz)

theorem wave_diff (ha : Summable (tilt a s)) :
    DifferentiableOn ℂ (wave a) {z : ℂ | z.im < s} :=
  differentiableOn_tsum_of_summable_norm
    (F := fun n (z : ℂ) => a n * exp (-(n:ℂ) * z * I))
    ha.norm (fun _ => by fun_prop) (isOpen_lt continuous_im continuous_const)
    (fun n z hz => term_bound a n (show z.im < s from hz).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail
end
