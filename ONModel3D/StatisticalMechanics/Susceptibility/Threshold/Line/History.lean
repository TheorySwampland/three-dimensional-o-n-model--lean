module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Row
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The true ratio of the reference predictions is kept in the record
estimate. The coarser power bound on that ratio is only used to start
the finite-moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

/-- `B` and `q` are the dyadic factors for the reference estimate and
the extra decay. `t` is the first exterior scale used in the comparison. -/
structure Rate where
  B : ℝ
  q : ℝ
  c : ℝ
  C : ℝ
  M : ℝ
  t : ℕ
  base : 1 < B
  extra : 1 < q
  lower : 0 < c
  upper : 0 < C
  bound : 0 < M

namespace Rate

variable (s : Rate)

theorem B_pos : 0 < s.B := zero_lt_one.trans s.base
theorem q_pos : 0 < s.q := zero_lt_one.trans s.extra

/-- Price for summing the successive changes of coefficient backwards. -/
def A := s.q * (s.C * s.B) / (s.q - 1)

theorem A_pos : 0 < s.A :=
  div_pos (mul_pos s.q_pos (mul_pos s.upper s.B_pos)) (sub_pos.mpr s.extra)

theorem A_eq : s.A * (s.q - 1) = s.q * (s.C * s.B) :=
  div_mul_cancel₀ _ (sub_pos.mpr s.extra).ne'

/-- Crude estimate for the initial coefficient. -/
def start := s.B ^ s.t * s.M / s.c

theorem start_pos : 0 < s.start :=
  div_pos (mul_pos (pow_pos s.B_pos _) s.bound) s.lower

end Rate

namespace Row

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : Row E} {s : Rate} {J k l : ℕ} {V : E}

/-- The two bounds on the reference hold on a finite row ending at `J`. -/
def History (r : Row E) (s : Rate) (J : ℕ) : Prop :=
  ∀ k, s.t ≤ k → k ≤ J → s.c ≤ s.B ^ k * r.D k ∧
    ∀ l, s.t ≤ l → l ≤ k → r.D l ≤ s.C * s.B ^ (k-l) * r.D k

/-- A record among the times already observed. Ties are allowed. -/
def Record (r : Row E) (s : Rate) (V : E) (k : ℕ) : Prop :=
  ∀ l, s.t ≤ l → l ≤ k → s.q ^ l * r.error V l ≤ s.q ^ k * r.error V k

theorem History.positive (h : r.History s J) (ht : s.t ≤ k) (hk : k ≤ J) :
    0 < r.D k :=
  pos_of_mul_pos_right (s.lower.trans_le (h k ht hk).1) (pow_pos s.B_pos _).le

theorem History.step (h : r.History s J) (V : E) (ht : s.t ≤ l) (hl : l < J) :
    |r.coeff V (l+1) - r.coeff V l| ≤ s.C * s.B * r.error V l := by
  have hp := h.positive (ht.trans (Nat.le_succ _)) hl
  have hc := (h (l+1) (ht.trans (Nat.le_succ _)) hl).2 l ht (Nat.le_succ _)
  rw [Nat.add_sub_cancel_left,pow_one] at hc
  apply le_of_mul_le_mul_right _ hp
  refine (r.change_le V (h.positive ht hl.le) hp (Nat.le_succ _)).trans ?_
  rw [mul_right_comm (s.C * s.B)]
  exact mul_le_mul_of_nonneg_right hc (r.error_nonneg V _)

theorem History.initial (h : r.History s J) (ht : s.t ≤ J) (hv : ‖V‖ ≤ s.M) :
    |r.coeff V s.t| ≤ s.start := by
  have hi := (r.coeff_le V (h.positive le_rfl ht)).trans ((r.contract _ _).trans hv)
  apply (le_div_iff₀ s.lower).mpr
  calc
    _ ≤ |r.coeff V s.t| * (s.B ^ s.t * r.D s.t) :=
      mul_le_mul_of_nonneg_left (h _ le_rfl ht).1 (abs_nonneg _)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hi (pow_pos s.B_pos _).le

/-- This estimate works both with the maximum attained at a record and
with an arbitrary upper envelope for the weighted errors. -/
theorem History.telescope (h : r.History s J) (hk : k ≤ J) {b : ℝ}
    (hb : 0 ≤ b)
    (he : ∀ n, s.t ≤ n → n ≤ k → s.q ^ n * r.error V n ≤ s.q ^ k * b)
    (ht : s.t ≤ l) (hl : l ≤ k) :
    |r.coeff V k - r.coeff V l| ≤ s.A * s.q ^ (k-l) * b := by
  suffices |r.coeff V k - r.coeff V l| ≤ s.A * (s.q ^ (k-l) - 1) * b from
    this.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) s.A_pos.le) hb)
  induction hl using Nat.decreasingInduction with
  | self => simp
  | of_succ l hl ih =>
    have hn : r.error V l ≤ s.q ^ (k-l) * b := by
      apply le_of_mul_le_mul_left _ (pow_pos s.q_pos l)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hl.le]
      exact he l ht hl.le
    have hs := (h.step V ht (hl.trans_le hk)).trans (mul_le_mul_of_nonneg_left hn
      (mul_pos s.upper s.B_pos).le)
    refine (abs_sub_le _ (r.coeff V (l+1)) _).trans
      ((add_le_add (ih (ht.trans (Nat.le_succ _))) hs).trans_eq ?_)
    have hp : s.q ^ (k-l) = s.q ^ (k-(l+1)) * s.q := by
      rw [← pow_succ, show k - (l+1) + 1 = k - l by omega]
    rw [hp]
    linear_combination -(s.q ^ (k-(l+1)) * b) * s.A_eq

theorem Record.bound (h : r.Record s V k) (ht : s.t ≤ l) (hl : l ≤ k) :
    r.error V l ≤ s.q ^ (k-l) * r.error V k := by
  apply le_of_mul_le_mul_left _ (pow_pos s.q_pos l)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hl]
  exact h l ht hl

theorem History.record_projection (h : r.History s J) (hk : k ≤ J)
    (hr : r.Record s V k) (he : 0 < r.error V k)
    (ht : s.t ≤ l) (hl : l ≤ k) :
    ‖r.P l (r.scaled V k)‖ ≤ (1+s.A) * s.q ^ (k-l) * (r.D l / r.D k) := by
  have hd := h.positive (ht.trans hl) hk
  have hi := h.positive ht (hl.trans hk)
  have hc := h.telescope hk he.le hr ht hl
  rw [scaled, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply (inv_mul_le_iff₀ (mul_pos hd he)).mpr
  refine (r.compare V hi k).trans ((mul_le_mul_of_nonneg_right
    (add_le_add (hr.bound ht hl) hc) hi.le).trans_eq ?_)
  field_simp

end Row

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end
