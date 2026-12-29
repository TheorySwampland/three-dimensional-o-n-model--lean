module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taylor estimates up to a one-sided boundary with a power bound on the
highest derivative. A scalar primitive controls the norm of the remainder. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Filter Finset Set
open scoped Topology

private def weight (j : ℕ) (t x : ℝ) : ℝ := (t - x) ^ j / (j.factorial : ℝ)

private def jet (f : ℕ → ℝ → ℂ) (n : ℕ) (t x : ℝ) : ℂ :=
  ∑ j ∈ range (n+1), weight j t x • f j x

private theorem weight_deriv (n : ℕ) (t x : ℝ) :
    HasDerivAt (weight (n+1) t) (-weight n t x) x := by
  have h := (((hasDerivAt_const x t).sub (hasDerivAt_id x)).fun_pow (n+1)).div_const
    ((n+1).factorial : ℝ)
  refine h.congr_deriv ?_
  change ((n+1:ℕ) : ℝ) * (t-x) ^ n * (0-1) / ((n+1).factorial : ℝ) =
    -((t-x) ^ n / (n.factorial : ℝ))
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hn : ((n+1:ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn, hfac]
  ring

private theorem jet_deriv {f : ℕ → ℝ → ℂ} {n : ℕ} {t x : ℝ}
    (hf : ∀ j ≤ n, HasDerivAt (f j) (f (j+1) x) x) :
    HasDerivAt (jet f n t) (weight n t x • f (n+1) x) x := by
  induction n with
  | zero =>
    have he : jet f 0 t = f 0 := by
      funext s
      simp [jet, weight]
    rw [he]
    simpa only [weight, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul] using hf 0 le_rfl
  | succ n ih =>
    rw [show jet f (n+1) t = fun s => jet f n t s + weight (n+1) t s • f (n+1) s from
      funext fun s => sum_range_succ _ (n+1)]
    have h := (ih fun j hj => hf j (hj.trans n.le_succ)).fun_add
      ((weight_deriv n t x).fun_smul (hf (n+1) le_rfl))
    refine h.congr_deriv ?_
    simp only [neg_smul]
    abel

private theorem jet_self (f : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) : jet f n t t = f 0 t := by
  rw [jet, sum_eq_single 0]
  · simp [weight]
  · intro j _ hj
    simp [weight, zero_pow hj]
  · simp

/-- A bound up to depth one suffices for the boundary value. -/
theorem edge_bound_near {f : ℕ → ℝ → ℂ} {M : ℕ → ℝ} {k : ℕ} {a : ℝ} {b : ℂ}
    (hk : 0 < k) (ha : a < (k:ℝ))
    (hf : ∀ j, j < k → ∀ t > (0:ℝ), HasDerivAt (f j) (f (j+1) t) t)
    (hb : ∀ j, j ≤ k → ∀ t > (0:ℝ), t ≤ 1 → ‖f j t‖ ≤ M j * t^(-a))
    (hl : Tendsto (f 0) (𝓝[>] 0) (𝓝 b)) :
    ‖b‖ ≤ (∑ i ∈ range k, M i / (i.factorial : ℝ)) +
      M k / ((k-1).factorial : ℝ) / ((k:ℝ)-a) := by
  cases k with
  | zero => exact (lt_irrefl 0 hk).elim
  | succ n =>
    let c := M (n+1) / (n.factorial : ℝ)
    let p := ((n+1:ℕ) : ℝ) - a
    have hp : 0 < p := sub_pos.mpr ha
    have hM (j : ℕ) (hj : j ≤ n+1) : ‖f j 1‖ ≤ M j := by
      simpa only [Real.one_rpow, mul_one] using hb j hj 1 one_pos le_rfl
    have hc : 0 ≤ c := div_nonneg ((norm_nonneg _).trans (hM (n+1) le_rfl)) (by positivity)
    refine le_of_tendsto hl.norm ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
    let P := jet f n t
    let d (s : ℝ) := weight n t s • f (n+1) s
    let A (s : ℝ) := c * (s ^ p / p) - c * (t ^ p / p)
    have hP (s : ℝ) (hs : 0 < s) : HasDerivAt P (d s) s :=
      jet_deriv fun j hj => hf j (Nat.lt_succ_of_le hj) s hs
    have hA (s : ℝ) (hs : 0 < s) : HasDerivAt A (c * s ^ ((n:ℝ)-a)) s := by
      have he : HasDerivAt (fun u : ℝ => u ^ p / p) (s ^ ((n:ℝ)-a)) s := by
        convert (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).div_const p using 1
        rw [show p - 1 = (n:ℝ)-a by simp only [p, Nat.cast_add, Nat.cast_one]; ring,
          mul_comm p, mul_div_cancel_right₀ _ hp.ne']
      exact (he.const_mul c).sub_const _
    have hd (s : ℝ) (hs : t ≤ s) (hs₁ : s ≤ 1) : ‖d s‖ ≤ c * s ^ ((n:ℝ)-a) := by
      have hs' := ht.1.trans_le hs
      have ha' : |t-s| ≤ s := by rw [abs_of_nonpos (sub_nonpos.mpr hs)]; linarith [ht.1]
      have hcoef : |t-s| ^ n / (n.factorial : ℝ) ≤ s ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha' _) (by positivity)
      calc
        ‖d s‖ = (|t-s| ^ n / (n.factorial : ℝ)) * ‖f (n+1) s‖ := by
          simp only [d, weight, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
            abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ ↑n.factorial)]
        _ ≤ (s ^ n / (n.factorial : ℝ)) * (M (n+1) * s ^ (-a)) :=
          mul_le_mul hcoef (hb (n+1) le_rfl s hs' hs₁) (norm_nonneg _) (by positivity)
        _ = c * s ^ ((n:ℝ)-a) := by
          rw [sub_eq_add_neg, Real.rpow_add hs', Real.rpow_natCast]
          dsimp only [c]
          ring
    have hr : ‖P t - P 1‖ ≤ c / p := by
      rw [norm_sub_rev]
      refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary'
        (f := fun s => P s - P t) (f' := d) (B := A) (a := t) (b := 1)
        (fun s hs => ((hP s (ht.1.trans_le hs.1)).sub_const _).continuousAt.continuousWithinAt)
        (fun s hs => ((hP s (ht.1.trans_le hs.1)).sub_const _).hasDerivWithinAt)
        (by simp [A]) (fun s hs => (hA s (ht.1.trans_le hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => (hA s (ht.1.trans_le hs.1)).hasDerivWithinAt)
        (fun s hs => hd s hs.1 (by linarith only [hs.2])) (right_mem_Icc.mpr ht.2.le)).trans ?_
      dsimp only [A]
      rw [Real.one_rpow, ← mul_div_assoc, mul_one]
      exact sub_le_self _ (mul_nonneg hc (div_nonneg (Real.rpow_nonneg ht.1.le _) hp.le))
    have h1 : ‖P 1‖ ≤ ∑ j ∈ range (n+1), M j / (j.factorial : ℝ) := by
      have habs : |t - 1| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le)]; linarith [ht.1]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      have hfactor : |t-1| ^ j / (j.factorial : ℝ) ≤ 1 / (j.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (pow_le_pow_left₀ (abs_nonneg _) habs j).trans_eq (one_pow j)
      have hj' : j ≤ n+1 := (mem_range.mp hj).le
      simp only [weight, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ ↑j.factorial)]
      exact (mul_le_mul hfactor (hM j hj') (norm_nonneg _) (by positivity)).trans_eq (by ring)
    calc
      ‖f 0 t‖ = ‖(P t - P 1) + P 1‖ := by rw [sub_add_cancel]; exact congrArg norm (jet_self f n t).symm
      _ ≤ ‖P t - P 1‖ + ‖P 1‖ := norm_add_le _ _
      _ ≤ _ := by
        simpa only [Nat.succ_sub_one, c, p, add_comm] using add_le_add hr h1

/-- Uniform Taylor bound at the right boundary. -/
theorem edge_bound {f : ℕ → ℝ → ℂ} {M : ℕ → ℝ} {k : ℕ} {a : ℝ} {b : ℂ}
    (hk : 0 < k) (ha : a < (k:ℝ))
    (hf : ∀ j, j < k → ∀ t > (0:ℝ), HasDerivAt (f j) (f (j+1) t) t)
    (hb : ∀ j, j ≤ k → ∀ t > (0:ℝ), ‖f j t‖ ≤ M j * t^(-a))
    (hl : Tendsto (f 0) (𝓝[>] 0) (𝓝 b)) :
    ‖b‖ ≤ (∑ i ∈ range k, M i / (i.factorial : ℝ)) +
      M k / ((k-1).factorial : ℝ) / ((k:ℝ)-a) :=
  edge_bound_near (M := M) hk ha hf (fun j hj t ht _ => hb j hj t ht) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
end
