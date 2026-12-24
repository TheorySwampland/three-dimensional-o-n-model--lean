module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Nat.Factorial.Basic

/-! A gas of independent letters, each of which shifts a point of an additive
monoid. Its expectation is the exponential of the operator adding one letter.
It is additive over countable sums, monotone, and commutes with factors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {L A : Type*} [AddCommMonoid A]

/-- Add one letter with weight `ρ` and displacement `μ`. -/
def step (μ : L → A) (ρ : L → ℝ≥0∞) (F : A → ℝ≥0∞) (m : A) : ℝ≥0∞ := ∑' l, ρ l * F (m + μ l)

/-- The sum over all finite sequences of letters, divided by the permutations. -/
def soup (μ : L → A) (ρ : L → ℝ≥0∞) (F : A → ℝ≥0∞) (m : A) : ℝ≥0∞ :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * (step μ ρ)^[n] F m

variable {μ : L → A} {ρ σ : L → ℝ≥0∞} {F G : A → ℝ≥0∞} {m : A}

theorem step_mono (hρ : ρ ≤ σ) (hF : F ≤ G) : step μ ρ F ≤ step μ σ G :=
  fun _ => tsum_le_tsum fun l => mul_le_mul' (hρ l) (hF _)

theorem step_iterate_mono (hρ : ρ ≤ σ) (hF : F ≤ G) (n : ℕ) :
    (step μ ρ)^[n] F ≤ (step μ σ)^[n] G := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_mono hρ ih

theorem soup_mono (hρ : ρ ≤ σ) (hF : F ≤ G) : soup μ ρ F ≤ soup μ σ G :=
  fun m => tsum_le_tsum fun n => mul_le_mul' le_rfl (step_iterate_mono hρ hF n m)

theorem step_tsum {ι : Type*} (F : ι → A → ℝ≥0∞) :
    step μ ρ (fun m => ∑' i, F i m) = fun m => ∑' i, step μ ρ (F i) m := by
  funext m
  simp only [step, ← ENNReal.tsum_mul_left]
  exact tsum_comm

theorem step_iterate_tsum {ι : Type*} (F : ι → A → ℝ≥0∞) (n : ℕ) :
    (step μ ρ)^[n] (fun m => ∑' i, F i m) = fun m => ∑' i, (step μ ρ)^[n] (F i) m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact step_tsum _

theorem soup_tsum {ι : Type*} (F : ι → A → ℝ≥0∞) :
    soup μ ρ (fun m => ∑' i, F i m) m = ∑' i, soup μ ρ (F i) m := by
  simp only [soup, step_iterate_tsum, ← ENNReal.tsum_mul_left]
  exact tsum_comm

theorem step_const_mul (c : ℝ≥0∞) (F : A → ℝ≥0∞) :
    step μ ρ (fun m => c * F m) = fun m => c * step μ ρ F m := by
  funext m
  simp only [step, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun l => mul_left_comm _ _ _

theorem step_iterate_const_mul (c : ℝ≥0∞) (F : A → ℝ≥0∞) (n : ℕ) :
    (step μ ρ)^[n] (fun m => c * F m) = fun m => c * (step μ ρ)^[n] F m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact step_const_mul _ _

theorem soup_const_mul (c : ℝ≥0∞) (F : A → ℝ≥0∞) :
    soup μ ρ (fun m => c * F m) m = c * soup μ ρ F m := by
  simp only [soup, step_iterate_const_mul, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun l => mul_left_comm _ _ _

theorem step_add (F G : A → ℝ≥0∞) : step μ ρ (F + G) = step μ ρ F + step μ ρ G := by
  funext m
  simp only [step, Pi.add_apply, mul_add]
  exact tsum_add

theorem step_iterate_add (F G : A → ℝ≥0∞) (n : ℕ) :
    (step μ ρ)^[n] (F + G) = (step μ ρ)^[n] F + (step μ ρ)^[n] G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, step_add]

theorem soup_add (F G : A → ℝ≥0∞) : soup μ ρ (F + G) m = soup μ ρ F m + soup μ ρ G m := by
  simp only [soup, step_iterate_add, Pi.add_apply, mul_add]
  exact tsum_add

theorem step_weight_add : step μ (ρ + σ) F = step μ ρ F + step μ σ F := by
  funext m
  simp only [step, Pi.add_apply, add_mul]
  exact tsum_add

theorem step_comm : step μ ρ (step μ σ F) = step μ σ (step μ ρ F) := by
  funext m
  simp only [step, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun l => tsum_congr fun k => ?_
  rw [mul_left_comm, add_right_comm]

/-- The empty sequence. -/
theorem le_soup : F m ≤ soup μ ρ F m := by
  refine le_trans ?_ (le_tsum _ 0)
  simp

/-- The sequences with one letter. -/
theorem step_le_soup : step μ ρ F m ≤ soup μ ρ F m := by
  refine le_trans ?_ (le_tsum _ 1)
  simp

/-- The empty sequence and the sequences with one letter. -/
theorem add_step_le_soup : F m + step μ ρ F m ≤ soup μ ρ F m := by
  refine le_trans ?_ (sum_le_tsum {0, 1})
  simp

theorem step_step_le_soup : step μ ρ (step μ ρ F) m ≤ 2 * soup μ ρ F m := by
  have h := le_tsum (fun n : ℕ =>
    (n.factorial : ℝ≥0∞)⁻¹ * (step μ ρ)^[n] F m) 2
  calc
    _ = 2 * ((Nat.factorial 2 : ℝ≥0∞)⁻¹ * (step μ ρ)^[2] F m) := by
      rw [← mul_assoc, Nat.factorial_two, Nat.cast_ofNat,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      rfl
    _ ≤ _ := mul_le_mul' le_rfl h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
