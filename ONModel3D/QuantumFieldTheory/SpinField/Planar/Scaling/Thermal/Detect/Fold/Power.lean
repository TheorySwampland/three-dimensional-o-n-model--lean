module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal

/-!
# Uniform moments of magnetic windows and their products
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

open Mesh.Grid (centered)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {a b l : ℕ} {i : Fin 2}

theorem variance (hν : Row β ν) (hr : 1 ≤ r) :
    Signal.variance ν (box r) (fun _ => (scale ν r)⁻¹) ≤ 27 := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hx : ∀ x ∈ box r, x - 0 ∈ box ⌊(r:ℝ)⌋₊ := by simp
  have h := Signal.variance_le_of_box hν hr' zero_le_one hx
    (w := fun _ => (scale ν r)⁻¹) (by
      intro x _
      rw [abs_of_nonneg (inv_nonneg.mpr (scale_nonneg ν r)), one_mul, Nat.floor_natCast]
      exact le_rfl)
  simpa only [one_pow,mul_one] using h

theorem signal_moment (hν : Row β ν) (hr : 1 ≤ r)
    (i : Fin 2) (a n : ℕ) :
    (∫ ω, |signal ν r i a ω|^n ∂ν.toMeasure) ≤ fee a n := by
  simp_rw [signal_power]
  exact (Signal.integral_even_le hν _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Signal.variance_nonneg hν _ _)
      (variance hν hr) (a*n)) (Nat.cast_nonneg _))

theorem signal_free (hν : Row β ν) (hr : 1 ≤ r)
    (i : Fin 2) (a n : ℕ) :
    normMoment β r n (signal ν r i a) ≤ fee a n := by
  simp only [normMoment, signal_power]
  exact (Signal.integral_even_volume_le hν
    (Cut.box_subset (by omega : r ≤ 4*r)) _ _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Signal.variance_nonneg hν _ _)
      (variance hν hr) (a*n)) (Nat.cast_nonneg _))

theorem mean_bound (hν : Row β ν) (hr : 1 ≤ r)
    (i : Fin 2) (a : ℕ) : |mean ν r i a| ≤ fee a 1 := by
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [pow_one] using signal_moment hν hr i a 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end
