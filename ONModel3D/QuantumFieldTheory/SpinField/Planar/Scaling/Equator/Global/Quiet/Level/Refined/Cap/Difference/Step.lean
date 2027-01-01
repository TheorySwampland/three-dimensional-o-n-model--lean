module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! High differences of prepared unit vectors evaluated on a growing family of quadratic forms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference


open Set
open Blend (Affine Prepared Price)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace fwdDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y z : H} {F : H → ℝ} {P r t B : ℝ}
    {Y Z : H →L[ℂ] H} {n k : ℕ}

variable {Y : ℕ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem apply_eq (Y : ℕ → H →L[ℂ] H) (Ω : H) (k a : ℕ) :
    ((fwdDiff (1:ℕ))^[k] Y a) Ω = (fwdDiff (1:ℕ))^[k] (fun i => Y i Ω) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',fwdDiff,_root_.sub_apply,
      Function.iterate_succ_apply',fwdDiff,ih,ih]

omit [CompleteSpace H] in
theorem operator (h : ∀ i ≤ 4*n, r^2 * ‖Y i‖ ≤ t) (a i : ℕ) (hi : a+i ≤ 4*n) :
    r^2 * ‖(fwdDiff (1:ℕ))^[i] Y a‖ ≤ 2^i*t := by
  induction i generalizing a with
  | zero => simpa using h a hi
  | succ i ih =>
    rw [Function.iterate_succ_apply',fwdDiff,pow_succ' (2:ℝ) i,mul_assoc (2:ℝ),two_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add (ih _ (by omega)) (ih _ (by omega))

structure Grid (M : VonNeumannAlgebra H) (Ω : H) (Y : ℕ → H →L[ℂ] H)
    (n : ℕ) (r t : ℝ) : Prop where
  positive : 0 < t
  small : t ≤ 1
  remote : ∀ i, Y i ∈ M.commutant
  normalized : ∀ i ≤ 4*n, ‖Y i Ω‖ ≤ 1
  norm : ∀ i ≤ 4*n, r^2 * ‖Y i‖ ≤ t
  model : ∃ x : ℕ → H, (fwdDiff (1:ℕ))^[n] x = 0 ∧ ∀ i ≤ 4*n, ‖Y i Ω - x i‖ ≤ t

theorem Grid.fit (h : Grid M Ω Y n r t) {a i : ℕ} (hi : a+i ≤ k) (hk : k ≤ 4*n) :
    Fits Ω r (2^k) ((fwdDiff (1:ℕ))^[i] Y a) := by
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show i ≤ k by omega)
  constructor
  · rw [apply_eq]
    exact (Difference.norm _ a i (fun j hj => h.normalized j
      (hj.2.trans (hi.trans hk)))).trans (by simpa using ht)
  exact (operator h.norm _ _ (hi.trans hk)).trans
    ((mul_le_of_le_one_right (by positivity) h.small).trans ht)

theorem Grid.tiny (h : Grid M Ω Y n r t) {a i : ℕ} (hn : n ≤ i)
    (hi : a+i ≤ k) (hk : k ≤ 4*n) :
    Fits Ω r (t*2^k) ((fwdDiff (1:ℕ))^[i] Y a) := by
  obtain ⟨x,hx,he⟩ := h.model
  have ht : (2:ℝ)^i*t ≤ t*2^k := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) h.positive.le
  constructor
  · rw [apply_eq]
    exact (replacement (fun i => Y i Ω) x he hx hn (hi.trans hk)).trans ht
  exact (operator h.norm _ _ (hi.trans hk)).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end
