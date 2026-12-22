module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform displacement and height increment of `growth/height.md` (1).
A displacement budget is summed at the actual lengths of the segments.
Only a Lipschitz factor, independent of each segment's radius, is multiplied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

open Budget

variable {δ η : ℝ} {k₀ k J N : ℕ} {X : ℕ → ℝ} {s : Segment} {L : List Segment}

theorem U_cons (δ : ℝ) (k₀ : ℕ) (hk : 0 < k) (s : Segment) (L : List Segment) :
    U δ k₀ (s :: L) =
      Real.exp (12 * amplitude δ k₀ k s * layers k s) * U δ k₀ L := by
  rw [U, U, ← Real.exp_add, mul_assoc 12 (amplitude _ _ _ _), amplitude_mul_layers _ _ hk]
  congr 1
  cases hs : s.long <;> simp [longCount, shortCount, hs] <;> ring

variable (ω : ℕ → Coeff)

theorem norm_compose_lipschitz (hδ : 0 ≤ δ) (k₀ : ℕ) (hk : 0 < k) (L : List Segment)
    (x y : Space) :
    ‖compose ω δ k₀ k L x - compose ω δ k₀ k L y‖ ≤ U δ k₀ L * ‖x - y‖ := by
  induction L with
  | nil => simp [U, longCount, shortCount]
  | cons s L ih =>
    rw [compose_cons, compose_cons, U_cons _ _ hk, mul_assoc]
    exact (norm_block_lipschitz ω (amplitude_nonneg hδ k₀ k s) _ _ _ _).trans
      (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

/-- The complete path is tested at lattice steps, each of which has
Euclidean length one. -/
theorem height_lipschitz (hδ : 0 ≤ δ) (k₀ : ℕ) (hk : 0 < k) (L : List Segment)
    (x y : Space) :
    |height ω δ k₀ k L x - height ω δ k₀ k L y| ≤ U δ k₀ L * ‖x - y‖ :=
  (abs_coord_le (compose ω δ k₀ k L x - compose ω δ k₀ k L y) 0).trans
    (norm_compose_lipschitz ω hδ k₀ hk L x y)

theorem norm_change_sub_le (hδ : 0 ≤ δ) (k₀ : ℕ) (hk : 0 < k) (s : Segment) (x : Space) :
    ‖change ω δ k₀ k s x - x‖ ≤ 12 * (δ + 1 / (k₀ : ℝ)^2) * 2^s.v := by
  refine (norm_block_sub_le ω (amplitude_nonneg hδ k₀ k s) s.v (layers k s) x).trans ?_
  rw [mul_assoc 12 (amplitude _ _ _ _), amplitude_mul_layers _ _ hk]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
  split
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left hδ

/-- Valid on any suffix with outer exponent bounded by `N`. -/
theorem norm_compose_sub_le (hL : Admissible X η k₀ k J N L) (hδ : 0 ≤ δ)
    (hk₀ : 0 < k₀) (hk : 0 < k) (x : Space) :
    ‖compose ω δ k₀ k L x - x‖ ≤ 24 * (δ + 1 / (k₀ : ℝ)^2) * 2^N := by
  induction L generalizing N with
  | nil => rw [compose_nil, sub_self, norm_zero]; positivity
  | cons s L ih =>
    have hs := (hL.valid s List.mem_cons_self).lt hk₀ hk
    have hv := hL.bounded s List.mem_cons_self
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show s.u + 1 ≤ N by omega)
    rw [pow_succ] at hpow
    let y := compose ω δ k₀ k L x
    let b := δ + 1 / (k₀ : ℝ)^2
    have hb : 0 ≤ b := by unfold b; positivity
    have h₁ := (norm_change_sub_le ω hδ k₀ hk s y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hv)
        (by positivity))
    have h₂ : ‖y - x‖ ≤ 12 * b * 2^N := by
      refine (ih hL.tail).trans ?_
      calc
        _ = 12 * b * (2^s.u * 2) := by unfold b; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [compose_cons]
    exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
      ((add_le_add h₁ h₂).trans_eq (by unfold b; ring))

theorem height_sub_le (hL : Admissible X η k₀ k J N L) (hδ : 0 ≤ δ)
    (hk₀ : 0 < k₀) (hk : 0 < k) (x : Space) :
    |height ω δ k₀ k L x - x 0| ≤ 24 * (δ + 1 / (k₀ : ℝ)^2) * 2^N :=
  (abs_coord_le (compose ω δ k₀ k L x - x) 0).trans
    (norm_compose_sub_le ω hL hδ hk₀ hk x)

theorem height_sub_lt (hL : Admissible X η k₀ k J N L) (hδ : 0 ≤ δ)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hsmall : 24 * (δ + 1 / (k₀ : ℝ)^2) < 1 / 8)
    (x : Space) : |height ω δ k₀ k L x - x 0| < 2^N / 8 :=
  (height_sub_le ω hL hδ hk₀ hk x).trans_lt
    ((mul_lt_mul_of_pos_right hsmall (by positivity : (0 : ℝ) < 2^N)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
