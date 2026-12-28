module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection.Incidence
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Weak.Exponential

/-!
# A factorial estimate with a finite trace term
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

open Finset NonGaussian.Pairing


variable {ι : Type} [LinearOrder ι]

private theorem erase_card {s : Finset ι} {i j : ι} {n : ℕ}
    (h : s.card = (n+1)*2) (hi : i ∈ s) (hj : j ∈ s.erase i) :
    ((s.erase i).erase j).card = n*2 := by
  rw [card_erase_of_mem hj, card_erase_of_mem hi, h]
  omega

theorem scaled (K : ι → ι → ℝ) (a : ℝ) {s : Finset ι} {n : ℕ} (h : s.card = n*2) :
    pairSum (fun i j => a * K i j) s = a^n * pairSum K s := by
  induction n generalizing s with
  | zero =>
    rw [card_eq_zero.mp (by simpa using h : s.card = 0)]
    simp
  | succ n ih =>
    have he : s.Nonempty := card_pos.mp (by omega)
    have hi := s.min'_mem he
    rw [pairSum_step _ hi (s.min'_le), pairSum_step K hi (s.min'_le), mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [ih (erase_card h hi hj), pow_succ]
    ring

def majorant (N n : ℕ) : ℝ :=
  ((N+n).factorial : ℝ) / N.factorial * (1/4 : ℝ)^n

theorem majorant_succ (N n : ℕ) :
    majorant N (n+1) = ((N:ℝ)+(n+1))/4 * majorant N n := by
  rw [majorant, majorant, ← Nat.add_assoc, Nat.factorial_succ, pow_succ]
  push_cast
  ring

theorem majorant_le (N n : ℕ) :
    majorant N n ≤ (2:ℝ)^N * (n.factorial * (1/2 : ℝ)^n) := by
  have hh : (((N+n).choose n : ℕ) : ℝ) ≤ (2:ℝ)^(N+n) := by
    exact_mod_cast Nat.choose_le_two_pow (N+n) n
  rw [majorant, ← Nat.add_choose_mul_factorial_mul_factorial]
  push_cast
  calc
    _ = (((N+n).choose n : ℕ) : ℝ) * (n.factorial * (1/4 : ℝ)^n) := by field_simp
    _ ≤ (2:ℝ)^(N+n) * (n.factorial * (1/4 : ℝ)^n) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [pow_add, mul_assoc, mul_left_comm ((2:ℝ)^n), ← mul_pow]; norm_num

theorem series (W : ι → ι → ℝ) (N : ℕ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hr : ∀ (s : Finset ι) (i : ι), (∑ j ∈ s.erase i, W i j) ≤
      (N:ℝ)/4 + s.card / 8)
    {s : Finset ι} {n : ℕ} (h : s.card = n*2) :
    pairSum W s ≤ (2:ℝ)^N * (n.factorial * (1/2 : ℝ)^n) := by
  refine le_trans ?_ (majorant_le N n)
  induction n generalizing s with
  | zero =>
    rw [card_eq_zero.mp (by simpa using h : s.card = 0)]
    simp [majorant]
  | succ n ih =>
    have he : s.Nonempty := card_pos.mp (by omega)
    have hi := s.min'_mem he
    rw [pairSum_step _ hi (s.min'_le), majorant_succ]
    refine (sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (ih (erase_card h hi hj)) (hW _ _)).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ((hr _ _).trans_eq ?_) (by unfold majorant; positivity)
    rw [h]
    push_cast
    ring

theorem trace_series {P : Type} [DecidableEq P] (e : ι ≃ P × Fin 2)
    {A : ℝ} (ha : 0 ≤ A) {N : ℕ} (hN : A ≤ (N:ℝ)/4)
    {s : Finset ι} {n : ℕ} (h : s.card = n*2) :
    pairSum (fun i j => if arg e i = arg e j then A else 1/8) s ≤
      (2:ℝ)^N * (n.factorial * (1/2 : ℝ)^n) := by
  refine series _ N (fun _ _ => by split <;> positivity) ?_ h
  intro t i
  calc
    _ ≤ ∑ j ∈ t.erase i, ((if mate e i = j then A else 0) + (1/8:ℝ)) := by
      refine sum_le_sum fun j hj => ?_
      by_cases he : arg e i = arg e j
      · have hb := ((fiber e i j).mp he.symm).resolve_left (mem_erase.mp hj).1
        rw [ite_eq_left he, ite_eq_left hb.symm]
        exact le_add_of_nonneg_right (by norm_num)
      · rw [ite_eq_right he]
        exact le_add_of_nonneg_left (by split <;> positivity)
    _ ≤ (N:ℝ)/4 + (t.card:ℝ)/8 := by
      rw [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
      refine add_le_add (by split <;> linarith) ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_erase_le) (by norm_num)

theorem exponential {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) (N : ℕ)
    (hm : ∀ n : ℕ, (∫ σ, F σ ^ n ∂ν.toMeasure) ≤
      (2:ℝ)^N * (n.factorial * (1/2 : ℝ)^n)) :
    (∫ σ, Real.exp (F σ) ∂ν.toMeasure) ≤ (2:ℝ)^N * 2 := by
  have hp : 0 < (2:ℝ)^N := by positivity
  let c := ENNReal.ofReal ((2:ℝ)^N)⁻¹
  have hc : c.toReal = ((2:ℝ)^N)⁻¹ := ENNReal.toReal_ofReal (by positivity)
  have : IsFiniteMeasure (c • ν.toMeasure) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hb := Weak.exponential (μ := c • ν.toMeasure) hF zero_le_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (fun n => by
      rw [integral_smul_measure, hc, smul_eq_mul, inv_mul_le_iff₀ hp]
      exact hm n)
  simp only [one_mul, integral_smul_measure, hc, smul_eq_mul, inv_mul_le_iff₀ hp] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection
end
