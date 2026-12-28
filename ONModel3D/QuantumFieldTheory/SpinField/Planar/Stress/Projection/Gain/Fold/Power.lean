module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal

/-!
# Uniform moments of magnetic windows and their products
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open Mesh.Grid (centered)
open Displacement.Posterior (Local normMoment)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {a b l : ℕ} {i : Fin 2}

def signal (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (i : Fin 2) (a : ℕ) :=
  (window ν r i)^(2*a)

def mean (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (i : Fin 2) (a : ℕ) :=
  ∫ ω, signal ν r i a ω ∂ν.toMeasure

def fee (a n : ℕ) : ℝ := ((a*n).factorial:ℝ) * 27^(a*n)

theorem fee_pos (a n : ℕ) : 0 < fee a n := by unfold fee; positivity

theorem signal_continuous (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (i : Fin 2) (a : ℕ) : Continuous (signal ν r i a) :=
  (Signal.continuous_field _ _ _).pow _

theorem signal_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (i : Fin 2) (a : ℕ) : Local r (signal ν r i a) := by
  refine ⟨.of_continuous (signal_continuous ..), ?_⟩
  intro σ τ h
  exact congrArg (· ^ (2*a)) (Signal.field_dependsOn _ (fun _ => (scale ν r)⁻¹) i h)

theorem variance (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r) :
    Signal.variance ν (box r) (fun _ => (scale ν r)⁻¹) ≤ 27 := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hx : ∀ x ∈ box r, x - 0 ∈ box ⌊(r:ℝ)⌋₊ := by simp
  have h := Signal.variance_le_of_box hν hr' zero_le_one hx
    (w := fun _ => (scale ν r)⁻¹) (by
      intro x _
      rw [abs_of_nonneg (inv_nonneg.mpr (scale_nonneg ν r)), one_mul, Nat.floor_natCast]
      exact le_rfl)
  simpa only [one_pow,mul_one] using h

theorem signal_power (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (i : Fin 2)
    (a n : ℕ) (ω : SpinConfiguration 2) :
    |signal ν r i a ω|^n = Signal.field (box r) (fun _ => (scale ν r)⁻¹) i ω ^ (2*(a*n)) := by
  rw [signal, Pi.pow_apply, abs_of_nonneg ((even_two_mul a).pow_nonneg _), ← pow_mul, mul_assoc]
  rfl

theorem signal_moment (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (i : Fin 2) (a n : ℕ) :
    (∫ ω, |signal ν r i a ω|^n ∂ν.toMeasure) ≤ fee a n := by
  simp_rw [signal_power]
  exact (Signal.integral_even_le hν _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Signal.variance_nonneg hν _ _)
      (variance hν hr) (a*n)) (Nat.cast_nonneg _))

theorem signal_free (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (i : Fin 2) (a n : ℕ) :
    normMoment r n (signal ν r i a) ≤ fee a n := by
  simp only [normMoment, signal_power]
  exact (Signal.integral_even_volume_le hν
    (Cut.box_subset (by omega : r ≤ 4*r)) _ _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Signal.variance_nonneg hν _ _)
      (variance hν hr) (a*n)) (Nat.cast_nonneg _))

theorem mean_bound (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (i : Fin 2) (a : ℕ) : |mean ν r i a| ≤ fee a 1 := by
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [pow_one] using signal_moment hν hr i a 1

theorem subtract_bound (x y : ℝ) (n : ℕ) : |x-y|^n ≤ 2^n * (|x|^n + |y|^n) := by
  have hh : |x-y| ≤ 2 * max |x| |y| := (abs_sub ..).trans (by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (pow_le_pow_left₀ (abs_nonneg _) hh n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
