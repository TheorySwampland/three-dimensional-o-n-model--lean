module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Edge
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A positive multiplicity forces its edge open. At multiplicity
zero close it with weight exp(-|x|). Summing the two branches gives
the original term, while summing the multiplicity at fixed branch
gives exactly the signed FK edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour

open Stress.Fixed.Gap.Arm.Tail

def gate (b : Option Bool) (n : ℕ) (x : ℝ) : ℝ :=
  let c := if n = 0 then Real.exp (-|x|) else 0
  match b with
  | none => 1
  | some false => c
  | some true => 1-c

def value (b : Option Bool) (x : ℝ) : ℝ :=
  match b with
  | none => Real.exp x
  | some false => Real.exp (-|x|)
  | some true => Real.exp x - Real.exp (-|x|)

def piece (b : Option Bool) (x : ℝ) (n : ℕ) :=
  x^n / (Nat.factorial n : ℝ) * gate b n x

theorem gate_mem (b : Option Bool) (n : ℕ) (x : ℝ) : gate b n x ∈ Set.Icc (0:ℝ) 1 := by
  have h := Real.exp_pos (-|x|)
  have h' : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  rcases b with _ | (_|_) <;> by_cases hn : n = 0 <;> simp [gate,hn,h.le,h']

theorem gate_abs (b : Option Bool) (n : ℕ) {x y : ℝ} (h : |x| = |y|) :
    gate b n x = gate b n y := by simp only [gate,h]

theorem gate_sum (n : ℕ) (x : ℝ) : ∑ b, gate (some b) n x = 1 := by
  simp [gate]

theorem continuous_gate (b : Option Bool) (n : ℕ) : Continuous (gate b n) := by
  change Continuous (fun x => gate b n x)
  rcases b with _ | (_|_) <;> by_cases hn : n = 0 <;> simp [gate,hn] <;> fun_prop

theorem value_edge (b : Bool) (j a d : ℝ) (hj : 0 ≤ j) : value (some b) (j * (a*d)) = FK.edge j a d b := by
  cases b
  · rw [FK.closed_formula]; simp only [value,abs_mul,abs_of_nonneg hj]
  · rw [FK.open_formula]; simp only [value,abs_mul,abs_of_nonneg hj]

theorem piece_sum (b : Option Bool) (x : ℝ) :
    HasSum (piece b x) (value b x) := by
  have hh := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at hh
  have hz : HasSum (piece (some false) x) (Real.exp (-|x|)) := by
    refine (hasSum_ite_eq (0:ℕ) (Real.exp (-|x|))).congr_fun fun n => ?_
    by_cases hn : n = 0 <;> simp [piece,gate,hn]
  rcases b with _ | (_|_)
  · exact hh.congr_fun fun n => by simp [piece,gate]
  · exact hz
  · refine (hh.sub hz).congr_fun fun n => ?_
    simp only [piece,gate,mul_sub,mul_one]

theorem piece_bound (b : Option Bool) {x y : ℝ} (h : |x| ≤ y) (n : ℕ) :
    |piece b x n| ≤ y^n / (Nat.factorial n : ℝ) := by
  rw [piece,abs_mul,abs_of_nonneg (gate_mem b n x).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (gate_mem b n x).2).trans ?_
  rw [abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h n) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour
end
