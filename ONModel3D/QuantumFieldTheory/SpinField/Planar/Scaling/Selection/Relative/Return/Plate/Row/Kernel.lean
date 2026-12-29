module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.Count
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two coordinate bounds give a product of one-dimensional summable
majorants for the ordinary two-point function on a planar row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open MeasureTheory NonGaussian NonGaussian.Threshold
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Bound by the product of the two coordinate weights at radius R.
The lower cutoff at one also covers a zero coordinate. -/
theorem point_kernel (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ), 1 ≤ R → ∀ (u : Site) (i j : Fin 3),
      |(u i:ℝ)| ≤ R → |(u j:ℝ)| ≤ R →
      twoPoint ν u ≤ C * axial ν R * (Position.weight (3/4) R (u i) * Position.weight (3/4) R (u j)) := by
  obtain ⟨η,_,B,hη,_,_,hB,hg⟩ := (Current.Twist.contact_bounds hν).growth
  let D : ℝ := max 1 (axial ν 0 / axial ν 1)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D*B,mul_pos (zero_lt_one.trans_le hD) hB,?_⟩
  intro R hR u i j hi hj
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hw : ∀ k : Fin 3, |(u k:ℝ)| ≤ R →
      twoPoint ν u ≤ D*B*axial ν R * (Position.weight (3/4) R (u k))^2 := by
    intro k hk
    let m := max 1 (u k).natAbs
    have hm : 1 ≤ m := le_max_left _ _
    have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    have hcast' : ((u k).natAbs:ℝ) = |(u k:ℝ)| := by
      rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    have hcast : (m:ℝ) = max 1 |(u k:ℝ)| := by
      change ((max 1 (u k).natAbs : ℕ):ℝ) = max 1 |(u k:ℝ)|
      rw [Nat.cast_max,Nat.cast_one,hcast']
    have hmR : m ≤ R := Nat.cast_le.mp (hcast.trans_le (max_le hR' hk))
    have hd : twoPoint ν u ≤ D * axial ν m := by
      refine (twoPoint_le_axial hν u k).trans ?_
      by_cases hz : (u k).natAbs = 0
      · rw [hz,show m = 1 by simp [m,hz]]
        exact (div_le_iff₀ (axial_pos hν 1)).mp (le_max_right _ _)
      · rw [show m = (u k).natAbs from max_eq_right (Nat.pos_of_ne_zero hz)]
        exact le_mul_of_one_le_left (axial_pos hν _).le hD
    have hratio : (1:ℝ) ≤ (R:ℝ)/m := (one_le_div hm').mpr (Nat.cast_le.mpr hmR)
    have hpow := Real.rpow_le_rpow_of_exponent_le hratio
      (sub_le_self (3/2:ℝ) hη.le)
    have hW : (Position.weight (3/4) R (u k))^2 = ((R:ℝ)/m)^(3/2:ℝ) := by
      rw [Position.weight,ite_eq_left hk,← hcast,← Real.rpow_mul_natCast (by positivity)]
      norm_num
    calc
      twoPoint ν u ≤ D * axial ν m := hd
      _ ≤ D * (B * ((R:ℝ)/m)^(3/2:ℝ) * axial ν R) :=
        mul_le_mul_of_nonneg_left (((hg m R hm hmR).2.2.2).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB.le)
            (axial_pos hν R).le)) (zero_le_one.trans hD)
      _ = D*B*axial ν R * (Position.weight (3/4) R (u k))^2 := by rw [hW]; ring
  have hf : 0 ≤ D*B*axial ν R := mul_nonneg (mul_nonneg (zero_le_one.trans hD) hB.le)
    (axial_pos hν R).le
  rcases le_total (Position.weight (3/4) R (u i)) (Position.weight (3/4) R (u j)) with h|h
  · refine (hw i hi).trans (mul_le_mul_of_nonneg_left ?_ hf)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left h (Position.weight_nonneg hR')
  refine (hw j hj).trans (mul_le_mul_of_nonneg_left ?_ hf)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right h (Position.weight_nonneg hR')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
