module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Support
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After multiplying by the volume of its smoothing ball, a point
sensor has uniformly bounded site coefficients in the same unit as
a physical source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Critical StatisticalMechanics MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Selection.Speed (spacing)

def pointCost := (Sphere.flatMass 0)⁻¹

theorem pointCost_pos : 0 < pointCost :=
  inv_pos.mpr (Sphere.flatMass_pos ⟨le_rfl,zero_le_one⟩)

theorem kernel_le {ρ : ℝ} (hρ : 0 < ρ) (x : Point 2) : ρ^3 * kernel ρ x ≤ pointCost := by
  have hf : Sphere.flatWeight 0 0 (ρ⁻¹ • x) ≤ 1 := by
    simp only [Sphere.flatWeight,zero_mul,zero_div,add_zero,one_rpow,one_mul]
    exact smoothTransition.le_one _
  have hm := Sphere.flatMass_pos (s := 0) ⟨le_rfl,zero_le_one⟩
  have he : ρ^3 * (ρ^3 * Sphere.flatMass 0)⁻¹ = pointCost := by
    unfold pointCost
    field_simp
  rw [kernel,← mul_assoc,he]
  exact mul_le_of_le_one_right pointCost_pos.le hf

namespace Frame

variable {F : Frame} {x : Point 2} {D : Finset Site} {z : Site}

theorem fraction_le (hρ : 0 < F.ρ) (x : Point 2) (z : Site) :
    F.ρ^3 * F.fraction x z ≤ pointCost * ((exp F.t)^3)⁻¹ := by
  have hi : (∫ y, F.tile z y) = ((exp F.t)^3)⁻¹ := by
    rw [tile,integral_indicator_one (F.cell_measurable z),Measure.real,volume_cell]
    change exp (-F.t)^3 = _
    rw [exp_neg,inv_pow]
  rw [fraction,← hi,← integral_const_mul,← integral_const_mul,
    ← integral_sub_left_eq_self (fun y => F.ρ^3 * F.portion x z y) volume x]
  refine integral_mono_of_nonneg (.of_forall fun y =>
    mul_nonneg (pow_nonneg hρ.le _) (portion_mem hρ x z (x-y)).1)
    ((F.tile_integrable z).const_mul _) (.of_forall fun y => ?_)
  change F.ρ^3 * F.portion x z (x-y) ≤ pointCost * F.tile z y
  rw [portion,sub_sub_cancel]
  by_cases h : Collision.cell (spacing F.t) y = z
  · rw [ite_eq_left h,tile,indicator_of_mem (show y ∈ Critical.cell (spacing F.t) z from h),
      Pi.one_apply,mul_one]
    exact kernel_le hρ _
  rw [ite_eq_right h,tile,indicator_of_notMem (show y ∉ Critical.cell (spacing F.t) z from h),
    mul_zero,mul_zero]

def pointSite (F : Frame) (x : Point 2) (z : Site) :=
  F.ρ^3 * F.fraction x z / amp F.ν F.t

theorem pointSite_nonneg (hρ : 0 < F.ρ) (x : Point 2) : 0 ≤ F.pointSite x :=
  fun z => div_nonneg (mul_nonneg (pow_nonneg hρ.le _) (fraction_mem hρ x z).1) (amp_pos ..).le

theorem pointSite_le (hρ : 0 < F.ρ) (x : Point 2) (z : Site) :
    F.pointSite x z ≤ pointCost * F.cellUnit := by
  rw [pointSite,cellUnit,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (fraction_le hρ _ _) (amp_pos ..).le

theorem Covers.pointSite_zero (h : F.Covers x D) (hρ : 0 < F.ρ) :
    ∀ z ∉ D, F.pointSite x z = 0 := by
  intro z hz
  rw [pointSite,fraction_zero hρ (lt_of_not_ge fun he => hz (h z he)),mul_zero,zero_div]

theorem Covers.probe (h : F.Covers x D) (hρ : 0 < F.ρ) :
    Price.probe D (F.pointSite x) = F.ρ^3 • F.point x := by
  funext σ
  rw [Price.probe,Pi.smul_apply,smul_eq_mul,point_sum hρ h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [pointSite]; ring

theorem covers_point (h : 1 ≤ F.ρ * exp F.t) (z : Site) :
    F.Covers (F.position z) (move z (box ⌈(2*F.ρ)*exp F.t⌉₊)) := by
  intro w hw
  rw [moved_iff]
  refine le_trans ?_ (Nat.le_ceil _)
  have he := mul_le_mul_of_nonneg_right hw (exp_pos F.t).le
  rw [add_mul,exp_neg,inv_mul_cancel₀ (exp_pos _).ne'] at he
  linarith only [h,he]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
