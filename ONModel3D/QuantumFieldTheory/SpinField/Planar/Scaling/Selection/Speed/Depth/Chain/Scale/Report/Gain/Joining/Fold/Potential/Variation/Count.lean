module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Argument
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Separate the varied root and the varied energy positions in the renormalization of a finite cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Finset PowerSeries UniqueCFT.Report
open Meet.Taylor (response partition series multiply series_coeff raw_zero partition_unit)
open scoped Classical

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (D W G : Ω → ℝ)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Chain.Scale.Report.Gain.Carrier.Balance
variable {I : Type}

variable (u : Ω → I) (Z : Ω → ℝ)

theorem count (x : Ω) (n : ℕ) :
    HasDerivAt (fun t : ℝ => Fibre.response p u (n+1) (D+t • W) G x)
      (((n:ℝ)+1)*singleSlot p u n D W G x) 0 := by
  rw [slot,← mul_assoc,mul_inv_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0),one_mul]
  exact successor (slice p u x) (fun z => D z.val) (fun z => W z.val) (fun z => G z.val) n

theorem varying (x : Ω) (n : ℕ) :
    HasDerivAt (fun t : ℝ => Fibre.response p u (n+1) (D+t • W) (G+t • Z) x)
      (((n:ℝ)+1)*singleSlot p u n D W G x + Fibre.response p u (n+1) D Z x) 0 := by
  have he := (count p D W G u x n).fun_add
    ((hasDerivAt_id' (0:ℝ)).fun_mul (count p D W Z u x n))
  simp only [zero_smul,add_zero,one_mul,zero_mul] at he
  simpa only [← responseLinear_apply,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] using he

def fraction (n : ℕ) := ((n:ℝ)+1) / (((n:ℝ)+1)+1)

theorem fraction_bound (n : ℕ) : |fraction n| ≤ 1 := by
  unfold fraction
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)

def difference (n : ℕ) := singleSlot p u n D W G - Fibre.response p u (n+1) D Z

theorem discrepancy (x : Ω) (n : ℕ) :
    HasDerivAt (fun t : ℝ => (((n+1:ℕ):ℝ)+1)⁻¹ *
      Fibre.response p u (n+1) (D+t • W) (G+t • Z) x)
      (Fibre.response p u (n+1) D Z x + fraction n * difference p D W G u Z n x) 0 := by
  convert (varying p D W G u Z x n).const_mul (((n+1:ℕ):ℝ)+1)⁻¹ using 1
  rw [difference,Pi.sub_apply,fraction,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem difference_swap (n : ℕ) :
    difference p D W G u Z n =
      singleSlot p u n D G W - singleSlot p u n D D Z := by
  rw [difference,swap p D W G,singleSlot_diagonal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
