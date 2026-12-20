module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Lower

/-! Iteration of the lowering map. In binomial coordinates it is the
sum of two successive coefficients, so its iterates have a direct finite formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {n m : ℕ} {w b : ℕ → ℝ}

theorem Discrete.congr (hw : Discrete n w) (h : ∀ j, j ≤ n → w j = b j) : Discrete n b := by
  refine ⟨fun j hj => (h j hj) ▸ hw.nonneg j hj,?_,?_⟩
  · intro j hj
    rw [← h _ hj,← h j (by omega),← h (j+1) (by omega)]
    exact hw.adjacent _ hj
  · intro i j k hij hjk hk
    rw [← h i (by omega),← h k hk,← h j (by omega)]
    exact hw.interval i j k hij hjk hk

theorem Discrete.div (hw : Discrete n w) {c : ℝ} (hc : 0 < c) :
    Discrete n (fun j => w j / c) := by
  refine ⟨fun j hj => div_nonneg (hw.nonneg j hj) hc.le,?_,?_⟩
  · intro j hj
    rw [div_mul_div_comm,div_pow,sq c]
    exact div_le_div_of_nonneg_right (hw.adjacent _ hj) (mul_nonneg hc.le hc.le)
  · intro i j k hij hjk hk
    simp only [div_pos_iff_of_pos_right hc]
    exact hw.interval i j k hij hjk hk

def descend (m : ℕ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ) * b (j+k)

@[simp] theorem descend_zero (b : ℕ → ℝ) : descend 0 b = b := by
  ext j
  simp [descend]

theorem descend_succ (m : ℕ) (b : ℕ → ℝ) (j : ℕ) :
    descend (m+1) b j = descend m b j + descend m b (j+1) := by
  have ht := Finset.sum_range_succ' (fun k => (m.choose k : ℝ) * b (j+k)) (m+1)
  rw [Finset.sum_range_succ _ (m+1)] at ht
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),Nat.cast_zero,zero_mul,add_zero,
    Nat.choose_zero_right,Nat.cast_one,one_mul] at ht
  unfold descend
  rw [Finset.sum_range_succ' _ (m+1)]
  have he (k : ℕ) : (m+1).choose (k+1) = m.choose k + m.choose (k+1) :=
    Nat.choose_succ_succ _ _
  simp only [he,Nat.cast_add,add_mul,Finset.sum_add_distrib,ht,Nat.choose_zero_right,
    Nat.cast_one,one_mul,add_zero]
  simp_rw [show ∀ k, j+1+k = j+(k+1) from fun k => by omega]
  ring

theorem lower_binWeight (n : ℕ) (b : ℕ → ℝ) (j : ℕ) (hj : j ≤ n) :
    lower n (binWeight (n+1) b) j = (n.choose j : ℝ) * (b j + b (j+1)) := by
  have hl := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_mul_succ_eq n j)
  have hr := congrArg (fun a : ℕ => (a : ℝ)) (Nat.add_one_mul_choose_eq n j)
  simp only [Nat.cast_mul,Nat.cast_sub (show j ≤ n+1 by omega),Nat.cast_add,Nat.cast_one] at hl hr
  unfold lower binWeight
  rw [div_eq_iff (by positivity)]
  linear_combination -b j * hl - b (j+1) * hr

theorem Discrete.descend (b : ℕ → ℝ) (h : Discrete (n+m) (binWeight (n+m) b)) :
    Discrete n (binWeight n (descend m b)) := by
  induction m generalizing n with
  | zero => simpa using h
  | succ m ih =>
    rw [show n + (m+1) = n+1+m by omega] at h
    apply (ih h).lower.congr
    intro j hj
    rw [lower_binWeight _ _ _ hj,binWeight,descend_succ]

def reducedSample (n m : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  descend m (fun i => w i / ((n+m).choose i : ℝ)) j / ((n+m : ℕ)+1 : ℝ)

theorem Discrete.reducedSample (hw : Discrete (n+m) w) :
    Discrete n (binWeight n (reducedSample n m w)) := by
  let b := fun i => w i / ((n+m).choose i : ℝ)
  have h : Discrete (n+m) (binWeight (n+m) b) := by
    apply hw.congr
    intro i hi
    have hp : 0 < ((n+m).choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
    exact (mul_div_cancel₀ _ hp.ne').symm
  apply ((Discrete.descend b h).div (show 0 < ((n+m : ℕ)+1 : ℝ) by positivity)).congr
  intro j _
  simp only [binWeight,Multi.reducedSample,b,mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
