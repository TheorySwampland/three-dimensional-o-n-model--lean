module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Gain

/-! Pointwise and row-wise estimates for the error in the squared kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {b : V → ℝ} {s t : ℝ}

/-- The two errors are a row loss times the new kernel, and the square
of a same-sign deficit. -/
def remainder (b : V → ℝ) (t s : ℝ) (x y : V) :=
  8 * s * t^2 * gap A b t x * A.T (t • b) x y + A.defect (t • b) x y ^ 2

theorem remainder_nonneg (hb : ∀ x, 0 ≤ b x) (ht : 0 ≤ t) (hs : 0 ≤ s) (x y : V) :
    0 ≤ remainder A b t s x y :=
  add_nonneg (mul_nonneg (mul_nonneg (by positivity) (gap_nonneg A hb ht x))
    (T_nonneg A _ _ _)) (sq_nonneg _)

theorem T_square (hb : ∀ x, 0 ≤ b x) (ht : 0 < t) (hk : ∀ x, A.source b x ≤ 2 * s)
    (x y : V) :
    A.T (t • b) x y ^ 2 ≤ 8 * A.K x y ^ 2 + remainder A b t s x y := by
  have hd : mixed A (t • b) x y ≤ 4 * A.K x y + 8 * s * t^2 * gap A b t x := by
    refine (mixed_gain A hb ht x y).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hk y]) (sq_nonneg _))
        (gap_nonneg A hb ht.le x)
  unfold mixed at hd
  have hh := mul_le_mul_of_nonneg_right hd (T_nonneg A (t • b) x y)
  unfold remainder
  linarith only [hh, sq_nonneg (A.T (t • b) x y - 4 * A.K x y),
    sq_nonneg (A.T (t • b) x y - A.defect (t • b) x y), sq_nonneg (A.defect (t • b) x y)]

theorem m_bound (hb : ∀ x, 0 ≤ b x) (ht : 0 ≤ t) (hk : ∀ x, A.source b x ≤ 2 * s)
    (x : V) : A.m (t • b) x ≤ 2 * t * s := by
  rw [m_row]
  exact (mul_le_mul_of_nonneg_left ((row_le_source A hb x ht).trans (hk x)) ht).trans_eq (by ring)

theorem defect_square (hb : ∀ x, 0 ≤ b x) (ht : 0 ≤ t) (hk : ∀ x, A.source b x ≤ 2 * s)
    (x y : V) :
    A.defect (t • b) x y ^ 2 ≤ 4 * t^2 * s^2 * A.defect (t • b) x y := by
  have hp (z : V) : 0 ≤ (t • b) z := mul_nonneg ht (hb _)
  have hm (z : V) := m_bound A hb ht hk z
  have he := (defect_le_mul A hp x y).trans
    (mul_le_mul (hm x) (hm y) (m_nonneg A hp y) ((m_nonneg A hp x).trans (hm x)))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (he.trans_eq (by ring)) (defect_nonneg A _ x y)

theorem remainder_row (hb : ∀ x, 0 ≤ b x) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hk : ∀ x, A.source b x ≤ 2 * s) (x : V) :
    (∑ y, b y * remainder A b t s x y) ≤
      16 * t^2 * s^2 * gap A b t x + 4 * t^2 * s^2 * loss A b x t := by
  have h : (∑ y, b y * remainder A b t s x y) ≤
      8 * s * t^2 * gap A b t x * row A b x t + 4 * t^2 * s^2 * loss A b x t := by
    rw [row, loss, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [remainder, mul_add, mul_left_comm (b y), mul_left_comm (4 * t^2 * s^2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (defect_square A hb ht hk x y) (hb y))
  refine h.trans (add_le_add ?_ le_rfl)
  have hg := gap_nonneg A hb ht x
  exact (mul_le_mul_of_nonneg_left ((row_le_source A hb x ht).trans (hk x))
    (show 0 ≤ 8 * s * t^2 * gap A b t x by positivity)).trans_eq (by ring)

theorem remainder_sum {ε W : ℝ} (he : 0 < ε) (hb : ∀ x, ε ≤ b x) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hk : ∀ x, A.source b x ≤ 2 * s)
    (hg : (∑ x, b x * gap A b t x) ≤ W) (hd : (∑ x, b x * loss A b x t) ≤ W) :
    (∑ x, ∑ y, remainder A b t s x y) ≤ 20 * t^2 * s^2 * W / ε^2 := by
  have hp (x : V) := he.le.trans (hb x)
  rw [le_div_iff₀ (sq_pos_of_pos he)]
  calc
    _ ≤ ∑ x, b x * ∑ y, b y * remainder A b t s x y := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [mul_comm, ← mul_assoc, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hb x) (hb y) he.le (hp x))
        (remainder_nonneg A hp ht hs x y)
    _ ≤ 16 * t^2 * s^2 * (∑ x, b x * gap A b t x) +
        4 * t^2 * s^2 * (∑ x, b x * loss A b x t) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      exact (mul_le_mul_of_nonneg_left (remainder_row A hp ht hs hk x) (hp x)).trans_eq (by ring)
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
      (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
