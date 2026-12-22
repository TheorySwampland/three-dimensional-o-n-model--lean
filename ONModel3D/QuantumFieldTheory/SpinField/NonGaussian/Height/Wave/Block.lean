module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change of coordinates on one interval of `growth/height.md`. The
coefficient at index `v` belongs to the wave of physical length `2^v`.
Within each block the smallest length acts first on the argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

/-- The first `n` consecutive dyadic waves starting at exponent `v`.
In a selected interval `n ≤ v`. -/
def block (ω : ℕ → Coeff) (θ : ℝ) : ℕ → ℕ → Space → Space
  | _, 0, x => x
  | v, n+1, x => phi (ω v) θ (2^v) (block ω θ (v-1) n x)

variable (ω : ℕ → Coeff) {θ : ℝ}

@[simp] theorem block_zero (θ : ℝ) (v : ℕ) (x : Space) : block ω θ v 0 x = x := rfl

theorem block_succ (θ : ℝ) (v n : ℕ) (x : Space) : block ω θ v (n+1) x =
    phi (ω v) θ (2^v) (block ω θ (v-1) n x) := rfl

theorem block_add (θ : ℝ) (v m n : ℕ) (x : Space) :
    block ω θ v (m+n) x = block ω θ v m (block ω θ (v-m) n x) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, block_succ, block_succ, ih]
    rw [Nat.sub_sub, Nat.add_comm 1]

theorem continuous_block (θ : ℝ) (v n : ℕ) :
    Continuous fun p : (ℕ → Coeff) × Space => block p.1 θ v n p.2 := by
  induction n generalizing v with
  | zero => exact continuous_snd
  | succ n ih =>
    exact (continuous_phi θ (2^v)).comp
      (((continuous_apply v).comp continuous_fst).prodMk (ih (v-1)))

/-- A block sees at most its total amplitude times the largest length. -/
theorem norm_block_sub_le (hθ : 0 ≤ θ) (v n : ℕ) (x : Space) :
    ‖block ω θ v n x - x‖ ≤ 12 * θ * n * 2^v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    let y := block ω θ (v-1) n x
    have h : ‖y - x‖ ≤ 12 * θ * n * 2^v :=
      (ih (v-1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le v 1)) (by positivity))
    rw [block_succ, Nat.cast_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans ?_
    exact (add_le_add (norm_phi_sub_le (ω v) hθ (by positivity) y) h).trans_eq (by ring)

theorem norm_block_lipschitz (hθ : 0 ≤ θ) (v n : ℕ) (x y : Space) :
    ‖block ω θ v n x - block ω θ v n y‖ ≤ Real.exp (12 * θ * n) * ‖x - y‖ := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [block_succ, block_succ]
    refine (norm_phi_lipschitz _ hθ (by positivity) _ _).trans ?_
    have he : 1 + 12 * θ ≤ Real.exp (12 * θ) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (mul_le_mul he (ih (v-1)) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]
    ring_nf

/-- A uniform bound in the reverse direction, valid throughout the
indicated small-amplitude range. No differentiability of an inverse is needed. -/
theorem norm_block_lower (hθ : 0 ≤ θ) (hsmall : 12 * θ ≤ 1 / 2)
    (v n : ℕ) (x y : Space) :
    ‖x - y‖ ≤ Real.exp (24 * θ * n) * ‖block ω θ v n x - block ω θ v n y‖ := by
  have he : 1 ≤ Real.exp (24 * θ) * (1 - 12 * θ) := by
    calc
      _ ≤ (24 * θ + 1) * (1 - 12 * θ) := by nlinarith only [mul_nonneg hθ (sub_nonneg.mpr hsmall)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith only [hsmall])
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    let x' := block ω θ (v-1) n x
    let y' := block ω θ (v-1) n y
    have hm : ‖x' - y'‖ ≤ Real.exp (24 * θ) *
        ‖phi (ω v) θ (2^v) x' - phi (ω v) θ (2^v) y'‖ := by
      calc
        _ ≤ Real.exp (24 * θ) * (1 - 12 * θ) * ‖x' - y'‖ :=
          le_mul_of_one_le_left (norm_nonneg _) he
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (norm_phi_lower _ hθ (by positivity) _ _)
            (Real.exp_pos _).le
    rw [block_succ, block_succ, Nat.cast_succ, mul_add, mul_one, Real.exp_add, mul_assoc]
    exact (ih (v-1)).trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
