module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Label
import Mathlib.Tactic

/-! The maximum coordinate controls both the half-open Fourier cutoff and the summable interpolation weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}

def height (k : Frequency) :=
  max (1:ℝ) (max |(k.1 : ℝ)| (max |(k.2 0 : ℝ)| |(k.2 1 : ℝ)|))

def majorant (k : Frequency) := Real.sqrt (height k) / height k ^ 4

theorem height_ge (k : Frequency) : 1 ≤ height k := le_max_left _ _

theorem height_pos (k : Frequency) : 0 < height k := zero_lt_one.trans_le (height_ge k)

theorem time_height (k : Frequency) : |(k.1 : ℝ)| ≤ height k :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem space_height (k : Frequency) (i : Fin 2) : |(k.2 i : ℝ)| ≤ height k := by
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  fin_cases i
  · exact le_max_left _ _
  exact le_max_right _ _

theorem majorant_nonneg (k : Frequency) : 0 ≤ majorant k := by
  unfold majorant
  positivity

theorem centered_of_abs {n : ℕ} {j : ℤ} (h : |(j:ℝ)| * 2 < n) :
    -(n:ℤ) ≤ 2*j ∧ 2*j < n := by
  have he : |j| * 2 < (n:ℤ) := by exact_mod_cast h
  have hi := neg_le_abs j
  have hu := le_abs_self j
  omega

theorem fundamental_of_height (hr : 0 < r) (hk : height k * 2 < L.val) :
    fundamental L r k := by
  have h₁ : (L.val:ℝ) ≤ (↑(r * L.val) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hr
  refine ⟨centered_of_abs ((mul_le_mul_of_nonneg_right (time_height k) zero_le_two).trans_lt
    (hk.trans_le h₁)),?_⟩
  rintro _ he i
  cases he
  exact centered_of_abs ((mul_le_mul_of_nonneg_right (space_height k i) zero_le_two).trans_lt hk)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
