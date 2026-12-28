module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Shape

/-!
# The exponent after two narrow gaps and a macroscopic gap

At each step a reflected square costs a factor two in the exponent.
Only the first two steps cost a factor proportional to m/n.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold

open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

open Real (exp)

def rate (d n m : ℕ) : ℝ :=
  match d with
  | 0 => ((m : ℝ)/n)^2
  | 1 => (m : ℝ)/n
  | _ => 1

theorem rate_nonneg (d n m : ℕ) : 0 ≤ rate d n m := by
  unfold rate
  split <;> positivity

theorem Scale.rate_le (a : Scale n k m) (d : ℕ) : rate d n m ≤ 1 := by
  have h₁ := a.wide
  have h₂ := a.narrow
  have hn : 0 < n := by omega
  have hr : (m : ℝ) / n ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast (by omega : m ≤ n))
  unfold rate
  split
  · exact pow_le_one₀ (by positivity) hr
  · exact hr
  · exact le_rfl

theorem Scale.one_le (a : Scale n k m) : 1 ≤ ((n : ℝ)/m)^2 := by
  have hm : 0 < m := lt_of_lt_of_le (by decide) a.wide
  have := a.narrow
  exact one_le_pow₀ ((one_le_div (by positivity : (0:ℝ) < m)).mpr
    (by exact_mod_cast (by omega : m ≤ n)))

theorem Scale.advance (a : Scale n k m) (i : Fin 3) :
    rate i.val n m ≤ 16 * ((gap n m i : ℝ) / n) * rate (i.val+1) n m := by
  have hm := a.wide
  have hm' := a.narrow
  have h₁ : (0 : ℝ) ≤ (m : ℝ)/n := by positivity
  fin_cases i
  · change ((m : ℝ) / n)^2 ≤ 16 * ((m : ℝ) / n) * ((m : ℝ) / n)
    nlinarith only [sq_nonneg ((m : ℝ)/n)]
  · change (m : ℝ)/n ≤ 16 * ((m : ℝ)/n) * 1
    linarith
  · change (1 : ℝ) ≤ 16 * (((n/8 : ℕ) : ℝ)/n) * 1
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_one, ← mul_div_assoc, one_le_div hn]
    exact_mod_cast (by omega : n ≤ 16*(n/8))

theorem terminal_cost {x U D C A B : ℝ} (hx : x^2 ≤ exp (U*A) * exp (D*A-B))
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    |x| ≤ exp ((C+U+D)*A) * exp (-(B/2)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine hx.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_nonneg hU hA, mul_nonneg hD hA, mul_nonneg hC hA]

theorem step_cost {x c C U D a H : ℝ} (h : Scale n k m)
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hH : 0 ≤ H)
    (hx : x ≤ C * exp ((C+U+D)*((n:ℝ)/m)^2) *
      exp (-(c * ((gap n m i : ℝ)/n) * (a * rate (i.val+1) n m * H / 2)))) :
    x ≤ exp ((C+(C+U+D))*((n:ℝ)/m)^2 - min 1 (c*a/32) * rate i.val n m * H) := by
  let A := ((n:ℝ)/m)^2
  have hcoeff : C ≤ exp (C*A) :=
    (le_mul_of_one_le_right hC.le h.one_le).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hrate : min 1 (c*a/32) * rate i.val n m * H ≤
      c * ((gap n m i : ℝ)/n) * (a * rate (i.val+1) n m * H / 2) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (rate_nonneg _ _ _)) hH).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.advance i)
      (by positivity : 0 ≤ c*a/32)) hH).trans_eq (by ring)
  refine hx.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, ← Real.exp_add, add_mul C]
  exact Real.exp_le_exp.mpr (by unfold A; linarith only [hrate])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold
end
