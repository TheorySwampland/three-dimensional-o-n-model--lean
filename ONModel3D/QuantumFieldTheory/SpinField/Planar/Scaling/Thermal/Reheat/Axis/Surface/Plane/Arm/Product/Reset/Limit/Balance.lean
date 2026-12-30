module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Finite.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Limit.Ratio

/-! The two conditional distributions give a ratio of square roots.
A regularized quotient approximates this ratio on every thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit

open Critical (Spacing)
open MeasureTheory
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Plane (data)
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm.Product.Reset.Finite (v u v_nonneg sqrt_splitWeight)
open Planar.Recovery.Plane.Arm.Product.Reset.Limit (share share_error)

variable (β : ℕ → Length.Band)

/-- The share of the second amplitude. The two amplitudes condition the hole
on the rest of the plane without the first, or without the second, far side. -/
def balance (a : ℕ → Spacing) (X Y Y' : Set ℂ) : Law.FunctionSpace := fun p w =>
  v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y' p) w /
    (v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y p) w +
      v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y' p) w)

theorem balance_bound (a : ℕ → Spacing) (X Y Y' : Set ℂ) (p : Index) (w : Law.Words p) :
    |balance β a X Y Y' p w| ≤ 1 := by
  have h₁ := v_nonneg (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y p) w
  have h₂ := v_nonneg (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y' p) w
  rw [balance, abs_of_nonneg (div_nonneg h₂ (add_nonneg h₁ h₂))]
  exact div_le_one_of_le₀ (le_add_of_nonneg_left h₁) (add_nonneg h₁ h₂)

theorem coordinate (a : ℕ → Spacing) {X Y Y' : Set ℂ} (hd : Disjoint X Y) (hd' : Disjoint X Y')
    {η : ℝ} (hη : 0 < η) (p : Index) (w : Law.Words p) (A B x y : ℝ) :
    |balance β a X Y Y' p w - share A B η x y| * √(Law.mass β p w) ≤
      |A * x * √(Law.reference β a X Y p w) - √(Law.mass β p w)| +
        |B * y * √(Law.reference β a X Y' p w) - √(Law.mass β p w)| +
          η * (√(Law.reference β a X Y p w) + √(Law.reference β a X Y' p w)) := by
  let μ := data (Surface.sample (β p.1) p.2.1)
  let m := √(UniqueCFT.Entropy.weight μ (rest (Law.bits a X p) w))
  have h₁ : √(Law.reference β a X Y p w) = m * v μ (Law.bits_le a X p) (Law.bits a Y p) w :=
    sqrt_splitWeight μ (Law.bits_le a X p) (Law.bits_le a Y p) (Law.bits_disjoint a X Y p hd) w
  have h₂ : √(Law.reference β a X Y' p w) = m * v μ (Law.bits_le a X p) (Law.bits a Y' p) w :=
    sqrt_splitWeight μ (Law.bits_le a X p) (Law.bits_le a Y' p) (Law.bits_disjoint a X Y' p hd') w
  rw [h₁, h₂]
  refine share_error hη (v_nonneg _ _ _ _) (v_nonneg _ _ _ _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) fun h => ?_
  refine Real.sqrt_eq_zero_of_nonpos (?_ : Law.mass β p w ≤ 0)
  exact (Hole.Entropy.weight_restrict_le μ Finset.sdiff_subset w).trans
    (Real.sqrt_eq_zero'.mp h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit
end
