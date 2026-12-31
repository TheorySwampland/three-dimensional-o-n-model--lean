module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Exterior
public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Reading
import ONModel3D.StatisticalMechanics.Stiffness.Color.Region
import Mathlib.Tactic.Ring

/-! The difference of the fixed and free bond energies has no internal
contribution. Its crossing bonds give exactly the linear source of the
exterior profile. The same profile therefore works for partition functions,
arbitrary pattern averages and local Laplace tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window

open ExternalField (Profile action axial fieldExpectation fieldResample moved source unit windowTest)
open Directional (adjacent)
open scoped InnerProductSpace

variable {N : ℕ+}

theorem exterior_source (β : ℝ) (Λ : Finset Site) (τ : SpinConfiguration N) (η : Pattern N Λ) :
    source Λ (exterior β Λ τ) 0 η =
      β * ∑ e ∈ incidentBonds Λ, ⟪field Λ (fun x => (τ x).val) η e.1,
        field Λ (fun x => (τ x).val) η (target e)⟫_ℝ -
      β * ∑ e ∈ incidentBonds Λ, ⟪field Λ 0 η e.1, field Λ 0 η (target e)⟫_ℝ := by
  let u := field Λ (fun x => (τ x).val) η
  let v := field Λ 0 η
  let g (x y : Site) : ℝ := ⟪u x, u y⟫_ℝ - ⟪v x, v y⟫_ℝ
  have hg (x y : Site) : g x y = g y x := by
    unfold g
    rw [real_inner_comm (u y), real_inner_comm (v y)]
  have hi : (∑ x ∈ Λ, ∑ y ∈ adjacent x with y ∈ Λ, g x y) = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    simp only [g, u, v, field, dite_eq_left hx, dite_eq_left (Finset.mem_filter.mp hy).2,
      sub_self]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  change _ = β * ∑ e ∈ incidentBonds Λ, g e.1 (target e)
  rw [Stiffness.Color.sum_incident Λ hg, hi, zero_div, zero_add,
    ← Finset.sum_coe_sort Λ (fun x => ∑ y ∈ adjacent x \ Λ, g x y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [exterior, x.property, ite_true, Pi.zero_apply, zero_mul, sub_zero, mul_assoc,
    Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (β * ·) (Finset.sum_congr rfl fun y hy => ?_)
  simp [g, u, v, field, x.property, (Finset.mem_sdiff.mp hy).2, PiLp.inner_apply, mul_comm]

theorem profile_weight (β : ℝ) (j : Fin N) (h : ℝ) (Λ : Finset Site)
    (τ : SpinConfiguration N) (η : Pattern N Λ) :
    Real.exp (h * ∑ i, (η i).val j) * weight β Λ (fun x => (τ x).val) η =
      Real.exp (action β Λ (profile β j h Λ τ) 0 η) := by
  have hs := ExternalField.Upper.source_add Λ (axial j h) 0 (exterior β Λ τ) 0 η
  rw [zero_add, ExternalField.Upper.source_axial, exterior_source] at hs
  simp only [ExternalField.Upper.fieldEnergy, unit, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul] at hs
  rw [action, profile, hs]
  unfold target weight
  rw [← Real.exp_add]
  apply congrArg Real.exp
  unfold field
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window
end
