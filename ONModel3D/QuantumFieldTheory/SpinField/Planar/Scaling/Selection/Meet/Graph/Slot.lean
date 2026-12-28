module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite radii for a slot selected from an arbitrary growing cut graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open PowerSeries Asymptotics Real

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {F : ι → Slot}

/-- All estimates at a fixed depth multiple, on any filter selecting
a single slot from each graph. -/
structure Control (l : Filter ι) (a : ι → ℝ) (F : ι → Slot) : Prop where
  bounded : ∀ m : ℕ, ∀ᶠ s in l,
    radius realNorm m (√(a s))⁻¹ (F s).series ≤ (F s).cost
  accuracy : ∀ R : ℕ, ∀ᶠ m in atTop, ∀ᶠ s in l,
    |(F s).prediction - WordJet.read m (F s).series| ≤ a s ^ R

/-- Ordinary words have bounded zeroth coefficients. At any fixed
positive degree the coefficient may grow subexponentially before
insertion of the displacement. -/
structure Growth (l : Filter ι) (a : ι → ℝ) (F : ι → Slot) : Prop where
  zero : ∀ᶠ s in l, |coeff 0 (F s).series| ≤ (F s).cost / 2
  positive : ∀ j : ℕ, (fun s => |coeff (j+1) (F s).series| *
    |(√(a s))⁻¹| ^ (j+1)) =o[l] fun s => (F s).cost

theorem Growth.bounded (h : Growth l a F) (m : ℕ) :
    ∀ᶠ s in l, radius realNorm m (√(a s))⁻¹ (F s).series ≤ (F s).cost := by
  have hs := IsLittleO.fun_sum (s := range m)
    (A := fun j s => |coeff (j+1) (F s).series| * |(√(a s))⁻¹| ^ (j+1))
    (fun j _ => h.positive j)
  filter_upwards [h.zero, hs.bound (by norm_num : (0:ℝ) < 1/2)] with s hz he
  have hc : 0 ≤ (F s).cost := by linarith only [hz, abs_nonneg (coeff 0 (F s).series)]
  rw [Real.norm_of_nonneg hc] at he
  simp only [radius_eq, sum_range_succ', realNorm_eq, pow_zero, mul_one]
  exact (add_le_add ((le_abs_self _).trans he) hz).trans_eq (by ring)

/-- A quarter-power allowance in each *individual* positive coefficient
suffices. The order threshold is not used in the per-leg constant. -/
theorem growth (ha : PositiveScale l a)
    (hz : ∀ᶠ s in l, |coeff 0 (F s).series| ≤ (F s).cost / 2)
    (hp : ∀ j : ℕ, ∀ᶠ s in l, |coeff (j+1) (F s).series| * √(√(a s)) ≤
      (F s).cost * a s ^ (j+1)) :
    Growth l a F := by
  refine ⟨hz, ?_⟩
  intro j
  apply isLittleO_iff.mpr
  intro ε hε
  have ht := ha.zero.sqrt.sqrt
  rw [Real.sqrt_zero, Real.sqrt_zero] at ht
  filter_upwards [ha.pos, hz, ha.zero.eventually_le_const zero_lt_one,
    hp j, ht.eventually_le_const hε] with s hs hzero hu he hv
  have hc : 0 ≤ (F s).cost := by linarith only [hzero, abs_nonneg (coeff 0 (F s).series)]
  have hr := Real.sqrt_pos.mpr hs
  have ht₁ : √(a s) ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  rw [Real.norm_of_nonneg hc, Real.norm_of_nonneg (by positivity),
    abs_of_pos (inv_pos.mpr hr)]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hr)
  calc
    _ = (|coeff (j+1) (F s).series| * √(√(a s))) * (√(a s))⁻¹ ^ (j+1) := by ring
    _ ≤ (F s).cost * a s ^ (j+1) * (√(a s))⁻¹ ^ (j+1) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = (F s).cost * √(a s) ^ (j+1) := by
      rw [mul_assoc, ← mul_pow, ← div_eq_mul_inv, Real.div_sqrt]
    _ ≤ (F s).cost * √(a s) :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one hr.le ht₁ (Nat.succ_ne_zero _)) hc
    _ = √(√(a s)) * (√(√(a s)) * (F s).cost) := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt hr.le, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hc) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
