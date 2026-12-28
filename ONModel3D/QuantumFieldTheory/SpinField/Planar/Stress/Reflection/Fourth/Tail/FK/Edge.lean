module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Count
import Mathlib.Tactic.Ring

/-!
# One-coordinate bond weights

The spin Boltzmann factor is included in the two branches. On a closed
bond the signs therefore disappear, and an open bond enforces equality.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK

open Critical.AxialComparison Uncolored.Tail
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval
open Classical

open Real

def chance (j a b : ℝ) (o : Bool) : ℝ :=
  let p := 1 - exp (-(2 * j * max (a * b) 0))
  if o then p else 1 - p

def edge (j a b : ℝ) (o : Bool) : ℝ :=
  exp (j * (a * b)) * chance j a b o

def coefficient (q : ℝ) (o : Bool) :=
  if o then exp q - exp (-q) else exp (-q)

theorem chance_sum (j a b : ℝ) : ∑ o, chance j a b o = 1 := by
  simp [chance]

theorem edge_sum (j a b : ℝ) : ∑ o, edge j a b o = exp (j * (a * b)) := by
  simp only [edge, ← Finset.mul_sum, chance_sum, mul_one]

theorem closed_formula (j a b : ℝ) :
    edge j a b false = exp (-(j * |a * b|)) := by
  simp only [edge, chance, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel, ← exp_add]
  rcases le_total 0 (a * b) with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring_nf
  · rw [max_eq_right h, abs_of_nonpos h]
    ring_nf

theorem open_formula (j a b : ℝ) :
    edge j a b true = exp (j * (a * b)) - exp (-(j * |a * b|)) := by
  have h := edge_sum j a b
  rw [Fintype.sum_bool, closed_formula] at h
  exact eq_sub_of_add_eq h

theorem edge_nonneg {j : ℝ} (hj : 0 ≤ j) (a b : ℝ) (o : Bool) : 0 ≤ edge j a b o := by
  cases o
  · rw [closed_formula]
    exact (exp_pos _).le
  · rw [open_formula, sub_nonneg, exp_le_exp, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_abs_le _) hj

theorem edge_zero (a b : ℝ) (o : Bool) : edge 0 a b o = if o then 0 else 1 := by
  cases o <;> simp [chance, edge]

theorem coefficient_nonneg {q : ℝ} (hq : 0 ≤ q) (o : Bool) : 0 ≤ coefficient q o :=
  ite_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_self hq))) (exp_pos _).le

variable {V E : Type}

theorem edge_signed (j : ℝ) (u : V → I) (c : V → Bool) (x y : V) (o : Bool) :
    edge j (signedCoordinate u c x) (signedCoordinate u c y) o =
      if o = true → c x = c y then coefficient (j * (radius u x * radius u y)) o else 0 := by
  have h := mul_nonneg (radius_nonneg u x) (radius_nonneg u y)
  cases o <;> cases hx : c x <;> cases hy : c y <;>
    simp [closed_formula, open_formula, signedCoordinate, coefficient, sign, hx, hy,
      abs_of_nonneg h]

variable [Fintype E]

def weight (x y : E → V) (J : E → ℝ) (u : V → I) (c : V → Bool) (b : E → Bool) : ℝ :=
  ∏ e, edge (J e) (signedCoordinate u c (x e)) (signedCoordinate u c (y e)) (b e)

theorem weight_nonneg (x y : E → V) {J : E → ℝ} (hJ : 0 ≤ J) (u : V → I) (c : V → Bool)
    (b : E → Bool) : 0 ≤ weight x y J u c b :=
  Finset.prod_nonneg fun e _ => edge_nonneg (hJ e) _ _ _

theorem continuous_weight (x y : E → V) (J : E → ℝ) (c : V → Bool) (b : E → Bool) :
    Continuous fun u => weight x y J u c b := by
  refine continuous_finsetProd _ fun e _ => ?_
  have hc (v : V) : Continuous (fun u => signedCoordinate u c v) :=
    (continuous_radius v).mul continuous_const
  cases h : b e <;> simp only [closed_formula, open_formula]
  · exact (((hc _).mul (hc _)).abs.const_mul _).neg.rexp
  · exact (((hc _).mul (hc _)).const_mul _).rexp.sub
      (((hc _).mul (hc _)).abs.const_mul _).neg.rexp

theorem sum_choice {ι : Type} [Fintype ι] (f : ι → Bool → ℝ) :
    (∑ g : ι → Bool, ∏ i, f i (g i)) = ∏ i, ∑ k, f i k := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem sum_weight (x y : E → V) (J : E → ℝ) (u : V → I) (c : V → Bool) :
    ∑ b, weight x y J u c b = signWeight x y J u c := by
  unfold weight
  rw [sum_choice (fun e => edge (J e) (signedCoordinate u c (x e)) (signedCoordinate u c (y e)))]
  simp only [edge_sum, signWeight, Real.exp_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK
end
