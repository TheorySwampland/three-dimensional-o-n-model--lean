module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Cover

/-! Layer increments of the exponential weight, with all centers
retained. Each center is charged for at most `2*t+1` layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

def weight (a : ℝ) (k : ℕ) : ℝ := Real.exp (a * k)

def rise (a : ℝ) (k : ℕ) : ℝ := weight a (k+1) - weight a k

theorem weight_pos (a : ℝ) (k : ℕ) : 0 < weight a k := Real.exp_pos _

@[simp] theorem weight_zero (a : ℝ) : weight a 0 = 1 := by simp [weight]

variable {a : ℝ} {d k t N : ℕ}

theorem rise_nonneg (ha : 0 ≤ a) (k : ℕ) : 0 ≤ rise a k :=
  sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_succ k)) ha))

theorem weight_le (ha : 0 ≤ a) (ht : a*t ≤ 1) {L : ℕ} (h : k ≤ d + L*t) :
    weight a k ≤ Real.exp L * weight a d := by
  rw [weight, weight, ← Real.exp_add, Real.exp_le_exp]
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h) ha
  push_cast at he
  linarith only [he, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) L)]

theorem rise_le (ha : 0 ≤ a) (ht : a*t ≤ 1) (hs : 1 ≤ t) (h : k ≤ d+t) :
    rise a k ≤ a * (Real.exp 2 * weight a d) := by
  have he : weight a k = Real.exp (-a) * weight a (k+1) := by
    unfold weight
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have h₂ := weight_le ha ht (L := 2) (k := k+1) (d := d) (by omega)
  rw [Nat.cast_ofNat] at h₂
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ ha)
  rw [rise,he]
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a))
    (weight_pos a (k+1)).le]

theorem rise_sum (h : d ≤ N) :
    (∑ k ∈ Finset.range N, if k < d then rise a k else 0) = weight a d - 1 := by
  have he : (Finset.range N).filter (fun k => k < d) = Finset.range d := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [← Finset.sum_filter, he]
  simp only [rise, Finset.sum_range_sub, weight_zero]

theorem rise_band (ha : 0 ≤ a) (ht : a*t ≤ 1) (hs : 1 ≤ t) (d N : ℕ) :
    (∑ k ∈ Finset.range N, if d ≤ k+t ∧ k ≤ d+t then rise a k else 0) ≤
      3 * (a*t) * Real.exp 2 * weight a d := by
  let S := (Finset.range N).filter fun k => d ≤ k+t ∧ k ≤ d+t
  have hc : S.card ≤ 3*t := by
    refine (Finset.card_le_card (t := Finset.Icc (d-t) (d+t)) ?_).trans ?_
    · intro k hk
      obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega,h₂⟩
    rw [Nat.card_Icc]
    omega
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum (s := S)
    (fun k hk => rise_le ha ht hs (Finset.mem_filter.mp hk).2.2)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hp := weight_pos a d
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) (by positivity)).trans_eq ?_
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
end
