module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Integral

/-! Unmarked thermal positions with one external wall reading. The
factorial now matches the number of positions. A small increase in the
forest exponent gives uniform integrability at each fixed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest (Dominated exponent exponent_pos cost cost_pos gain size size_pos
  mass positions roots parents Radius)

variable {I : Type} [Fintype I] [DecidableEq I] {J M n k : ℕ} {a C : ℝ}

/-- A common exponential factor for the unmarked series. -/
def factor (M J : ℕ) (a C : ℝ) := (1 + C * (2 * cost M (exponent a J))) * Real.exp 1

theorem factor_pos (M : ℕ) (hC : 0 < C) (ha : 0 < a) (he : exponent a J < 3) :
    0 < factor M J a C := by
  have := cost_pos M (exponent_pos ha J) he
  unfold factor
  positivity

theorem mass_bound {U : (Fin k → LatticeBond) → ℝ} (h : Dominated M n J a C U)
    (hn : 0 < n) (hJ : 0 < J) (hC : 0 < C) (ha : 0 < a) (he : exponent a J < 3) :
    ‖mass M n U / (k.factorial : ℝ)‖ ≤ majorant (factor M J a C) (gain a J) k := by
  let D := C * (2 * cost M (exponent a J))
  have hc := cost_pos M (exponent_pos ha J) he
  have hd : 0 < D := by unfold D; positivity
  have hb := h.mass_bound hn hJ hC ha he
  simp only [Fintype.card_fin] at hb
  have hm : |mass M n U| ≤ mass M n (fun x => |U x|) := by
    rw [mass, mass, abs_div, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ)^3)^Fintype.card (Fin k))]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hs := size_pos k
  have hf : size k ^ k / (k.factorial : ℝ) ≤ Real.exp 1 ^ (k + 1) := by
    refine (Real.pow_div_factorial_le_exp _ hs.le k).trans_eq ?_
    rw [← Real.exp_natCast_mul, mul_one, size, Nat.cast_add, Nat.cast_one, add_comm]
  have hp : D ^ k ≤ (1 + D) ^ (k + 1) :=
    (pow_le_pow_left₀ hd.le (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hd.le) (by omega))
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k.factorial)]
  refine (div_le_div_of_nonneg_right (hm.trans hb) (by positivity)).trans ?_
  rw [← mul_assoc, mul_div_right_comm, mul_div_assoc, majorant, factor, mul_pow _ (Real.exp 1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hp hf (by positivity) (by positivity))
    (by unfold size; positivity)

private def forest (n J : ℕ) (a C : ℝ) (x : I → LatticeBond) (r : I → ℝ) : ℝ :=
  C ^ Fintype.card I * ∑ s ∈ roots I J, ∑ p ∈ parents s,
    Thermal.Dose.Forest.weight n a s p x r

private theorem forest_nonneg (hC : 0 < C) (n J : ℕ) (a : ℝ)
    (x : I → LatticeBond) (r : I → ℝ) : 0 ≤ forest n J a C x r :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- At each fixed order and tolerance, the bounded part is independent
of the lattice spacing and of the chosen radius allocation. -/
def floorCost (I : Type) [Fintype I] [DecidableEq I] (J : ℕ) (a a' C δ : ℝ) :=
  C ^ Fintype.card I * ∑ s ∈ roots I J, ∑ _p ∈ parents s,
    Real.exp (a * (-Real.log δ / (a' - a)))

theorem floorCost_nonneg (I : Type) [Fintype I] [DecidableEq I] (J : ℕ)
    (a a' δ : ℝ) (hC : 0 < C) : 0 ≤ floorCost I J a a' C δ :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

private theorem exponential {δ a' : ℝ} (ha : 0 < a) (ha' : a < a') (hδ : 0 < δ) (z : ℝ) :
    Real.exp (a * z) ≤ Real.exp (a * (-Real.log δ / (a' - a))) + δ * Real.exp (a' * z) := by
  by_cases hz : z ≤ -Real.log δ / (a' - a)
  · exact le_add_of_le_of_nonneg
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ha.le)) (by positivity)
  have h := (div_lt_iff₀ (sub_pos.mpr ha')).mp (lt_of_not_ge hz)
  refine le_add_of_nonneg_of_le (Real.exp_pos _).le ?_
  rw [← Real.exp_log hδ, ← Real.exp_add, Real.exp_le_exp]
  linarith only [h]

/-- Inflate only the position exponent. The error term can be integrated
with the original forest theorem, at the inflated exponent. -/
theorem inflate {U : (I → LatticeBond) → ℝ} (h : Dominated M n J a C U)
    {δ a' : ℝ} (hC : 0 < C) (ha : 0 < a) (ha' : a < a') (hδ : 0 < δ) :
    ∃ V, Dominated M n J a' C V ∧ ∀ x ∈ positions I M n,
      |U x| ≤ floorCost I J a a' C δ + δ * |V x| := by
  choose! r hr hu using h
  let V := fun x => forest n J a' C x (r x)
  have hn (x) : 0 ≤ V x := forest_nonneg hC n J a' x (r x)
  refine ⟨V, fun x hx => ⟨r x, hr x hx, (abs_of_nonneg (hn x)).le⟩, fun x hx => ?_⟩
  refine (hu x hx).trans ?_
  rw [abs_of_nonneg (hn x)]
  dsimp only [V, forest, floorCost]
  rw [mul_left_comm δ, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC.le _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => exponential ha ha' hδ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
