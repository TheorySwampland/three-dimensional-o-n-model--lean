module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit.Balance
import Mathlib.Tactic.Ring

/-! The two thermal shares add to one on the vacuum.
Each share exchanges the corresponding split-law roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit

open Critical (Spacing)
open MeasureTheory
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Plane (data)
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm.Product.Reset.Finite (v sqrt_splitWeight)
open UniqueCFT.Entropy (weight_nonneg)

variable (β : ℕ → Length.Band)

variable (a : ℕ → Spacing) (X Y Q : Set ℂ)

private theorem v_pos (p : Index) (w : Law.Words p) (hw : Law.mass β p w ≠ 0) :
    0 < v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Q p) w := by
  have hm : 0 < Law.mass β p w := (weight_nonneg _ _).lt_of_ne hw.symm
  refine Real.sqrt_pos.mpr ?_
  have hz : (Patch.total p \ (Law.bits a X p ∪ Law.bits a Q p)) ⊆ Patch.total p := Finset.sdiff_subset
  have h₁ := hm.trans_le (Hole.Entropy.weight_restrict_le (data (Surface.sample (β p.1) p.2.1)) hz w)
  have h₂ := hm.trans_le (Hole.Entropy.weight_restrict_le (data (Surface.sample (β p.1) p.2.1))
    (Finset.union_subset (Law.bits_le a X p) hz) w)
  rw [Hole.Entropy.factor_eq_div _ _ hz w h₁.ne']
  exact div_pos h₂ h₁

theorem balance_add (p : Index) (w : Law.Words p) (hw : Law.mass β p w ≠ 0) :
    balance β a X Y Q p w + balance β a X Q Y p w = 1 := by
  have h₁ := v_pos β a X Y p w hw
  have h₂ := v_pos β a X Q p w hw
  rw [balance, balance, add_comm (v _ _ (Law.bits a Q p) w), ← add_div, add_comm]
  exact div_self (add_pos h₁ h₂).ne'

theorem balance_state (V : Ultrafilter Index) :
    Law.op V (balance β a X Y Q) (balance_bound β a X Y Q) (Ultra.vector V (Surface.state β)) +
      Law.op V (balance β a X Q Y) (balance_bound β a X Q Y) (Ultra.vector V (Surface.state β)) =
        Ultra.vector V (Surface.state β) := by
  rw [Law.op, Law.op, Ultra.operator_vector, Ultra.operator_vector, ← map_add]
  refine Ultra.vector_eq V (.of_forall fun p => PiLp.ext fun w => ?_)
  change (Law.row _ p ((Surface.state β).val p) + Law.row _ p ((Surface.state β).val p)) w = _
  rw [PiLp.add_apply, Law.row_apply, Law.row_apply, ← add_mul, ← Complex.ofReal_add]
  by_cases hw : Law.mass β p w = 0
  · have h : ((Surface.state β).val p) w = 0 := by
      change ((√(Law.mass β p w) : ℝ) : ℂ) = 0
      rw [hw, Real.sqrt_zero, Complex.ofReal_zero]
    rw [h, mul_zero]
  · rw [balance_add β a X Y Q p w hw, Complex.ofReal_one, one_mul]

theorem balance_root (V : Ultrafilter Index) (hd : Disjoint X Y) (hd' : Disjoint X Q) :
    Law.op V (balance β a X Y Q) (balance_bound β a X Y Q) (Ultra.vector V (Law.root β a X Y hd)) =
      Law.op V (balance β a X Q Y) (balance_bound β a X Q Y) (Ultra.vector V (Law.root β a X Q hd')) := by
  rw [Law.op, Law.op, Ultra.operator_vector, Ultra.operator_vector]
  refine Ultra.vector_eq V (.of_forall fun p => PiLp.ext fun w => ?_)
  change (Law.row _ p ((Law.root β a X Y hd).val p)) w = (Law.row _ p ((Law.root β a X Q hd').val p)) w
  have h₁ : √(Law.reference β a X Y p w) = √(UniqueCFT.Entropy.weight (data (Surface.sample (β p.1) p.2.1)) (rest (Law.bits a X p) w)) *
      v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y p) w :=
    sqrt_splitWeight _ (Law.bits_le a X p) (Law.bits_le a Y p) (Law.bits_disjoint a X Y p hd) w
  have h₂ : √(Law.reference β a X Q p w) = √(UniqueCFT.Entropy.weight (data (Surface.sample (β p.1) p.2.1)) (rest (Law.bits a X p) w)) *
      v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Q p) w :=
    sqrt_splitWeight _ (Law.bits_le a X p) (Law.bits_le a Q p) (Law.bits_disjoint a X Q p hd') w
  rw [Law.row_apply, Law.row_apply, Law.root_apply, Law.root_apply, h₁, h₂, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, balance, balance, add_comm (v _ _ (Law.bits a Q p) w)]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit
end
