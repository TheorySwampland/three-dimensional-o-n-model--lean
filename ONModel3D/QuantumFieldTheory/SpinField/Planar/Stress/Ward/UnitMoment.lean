module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Isotropic

/-! The first moment of the leading stress density is an isotropic tensor.
Its scalar multiplier can therefore be fixed by one reference dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open Critical.Interaction hiding radius
open QFTInfra.CFT Stress.Geometry

variable {Δ : ℝ} {n : ℕ} {y : Config 2 n}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}

theorem angular_radial (u : Point 2) (b : Fin 3) :
    (∑ a, angular u a b * u a) = (2/3:ℝ) * u b := by
  by_cases hu : u = 0
  · simp [hu]
  have he (a : Fin 3) :
      angular u a b * u a = ((radius u ^ 2)⁻¹ * u b) * (u a)^2 -
        if a = b then (1/3:ℝ) * u a else 0 := by
    simp only [angular, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.one_apply, smul_eq_mul]
    split <;> ring
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hs : radius u ^ 2 = ∑ i, u i ^ 2 := StressTensor.Charge.Window.radius_square u
  rw [← hs]
  have hp := radius_pos hu
  field_simp
  ring

def shellProfile (Δ r : ℝ) : ℝ :=
  -(3 * Δ) / (8 * Real.pi) * (1/r^3) * (2 * deriv innerGate (r^2)) * (2/3)

theorem leading_traction (Δ : ℝ) (b : Fin 3) (u : Point 2) :
    (∑ t, leadingEntry Δ t b u * unitPartial t u) = shellProfile Δ (radius u) * u b := by
  let c := -(3 * Δ) / (8 * Real.pi) * (1 / radius u ^ 3) * (2 * deriv innerGate (radius u ^ 2))
  have he (t : Fin 3) : leadingEntry Δ t b u * unitPartial t u =
      c * (angular u t b * u t) := by
    rw [unitPartial_eq, leadingEntry]
    unfold c
    ring
  simp only [he, ← Finset.mul_sum, angular_radial]
  unfold c shellProfile
  ring

def firstCoefficient (Δ : ℝ) (a b : Fin 3) := -moment2 (shellProfile Δ) b a

theorem firstCoefficient_diag (Δ : ℝ) (a : Fin 3) :
    firstCoefficient Δ a a = firstCoefficient Δ 0 0 :=
  congrArg Neg.neg (moment2_diag _ a 0)

theorem firstCoefficient_off (Δ : ℝ) {a b : Fin 3} (hab : a ≠ b) :
    firstCoefficient Δ a b = 0 := by
  rw [firstCoefficient, moment2_off _ hab.symm, neg_zero]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
