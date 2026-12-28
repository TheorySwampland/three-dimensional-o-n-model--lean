module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Cross

/-! Arithmetic of the root factors in the finite-order induction.
A constant magnetic dummy counts as two legs. A group containing it
does not require either charged or centered decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Finset

variable {I : Type} {p v W : ℝ} {i j : ℕ}

def signal (p v : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then p else if j = 1 then v else 1

theorem signal_pos (hp : 0 < p) (hv : 0 < v) (j : ℕ) : 0 < signal p v j := by
  unfold signal
  split_ifs <;> first | assumption | exact zero_lt_one

theorem signal_le (hp : p ≤ W) (hv : v^2 ≤ W) (hw : 1 ≤ W) (j : ℕ) :
    signal p v j ≤ W := by
  have h : v ≤ W := by nlinarith
  unfold signal
  split_ifs <;> assumption

theorem combine (hp : 0 < p) (hv : 0 < v) (hp' : p ≤ W) (hv' : v^2 ≤ W)
    (hw : 1 ≤ W) (i j : ℕ) :
    signal p v i * signal p v j ≤ W * signal p v (i+j) := by
  by_cases hi : i = 0
  · subst i
    rw [zero_add,show signal p v 0 = p by simp [signal]]
    exact mul_le_mul_of_nonneg_right hp' (signal_pos hp hv _).le
  by_cases hj : j = 0
  · subst j
    rw [add_zero,show signal p v 0 = p by simp [signal],mul_comm]
    exact mul_le_mul_of_nonneg_right hp' (signal_pos hp hv _).le
  rw [show signal p v (i+j) = 1 by
    rw [signal,ite_eq_right (by omega),ite_eq_right (by omega)],mul_one]
  by_cases hi' : i = 1
  · by_cases hj' : j = 1
    · subst i j
      simpa [signal,sq] using hv'
    rw [show signal p v j = 1 by simp [signal,hj,hj'],mul_one]
    exact signal_le hp' hv' hw i
  rw [show signal p v i = 1 by simp [signal,hi,hi'],one_mul]
  exact signal_le hp' hv' hw j

theorem product_signal (hp : 0 < p) (hv : 0 < v) (hp' : p ≤ W) (hv' : v^2 ≤ W)
    (hw : 1 ≤ W) (n : I → ℕ) {s : Finset I} (hs : s.Nonempty) :
    W * (∏ i ∈ s, signal p v (n i)) ≤ W^s.card * signal p v (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    rw [prod_insert hi,card_insert_of_notMem hi,sum_insert hi,pow_succ]
    calc
      _ = signal p v (n i) * (W * ∏ j ∈ s, signal p v (n j)) := by ring
      _ ≤ signal p v (n i) * (W^s.card * signal p v (∑ j ∈ s, n j)) :=
        mul_le_mul_of_nonneg_left (ih hn) (signal_pos hp hv _).le
      _ = W^s.card * (signal p v (n i) * signal p v (∑ j ∈ s, n j)) := by ring
      _ ≤ W^s.card * (W * signal p v (n i + ∑ j ∈ s, n j)) :=
        mul_le_mul_of_nonneg_left (combine hp hv hp' hv' hw _ _)
          (pow_nonneg (zero_le_one.trans hw) _)
      _ = _ := by ring

/-- A thermal slot has weight zero in the count. -/
def legs (q : I → Prop) [DecidablePred q] (flag : Bool) (A : Finset I) : ℕ :=
  ∑ i ∈ A, if q i then 0 else if flag then 1 else 2

theorem legs_zero {q : I → Prop} [DecidablePred q] {flag : Bool} {A : Finset I} :
    legs q flag A = 0 ↔ ∀ i ∈ A, q i := by
  simp only [legs,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  split_ifs <;> simp_all

theorem legs_one [DecidableEq I] {q : I → Prop} [DecidablePred q] {flag : Bool}
    {A : Finset I} (h : legs q flag A = 1) :
    flag = true ∧ ∃ i ∈ A, ¬q i ∧ ∀ j ∈ A, j ≠ i → q j := by
  classical
  have hh : ¬ ∀ i ∈ A, q i := fun hu => by
    have he := (legs_zero (flag := flag)).mpr hu
    omega
  push Not at hh
  obtain ⟨i,hi,hn⟩ := hh
  rw [legs,← add_sum_erase _ _ hi,ite_eq_right hn] at h
  have hf : flag = true := by split_ifs at h <;> first | assumption | omega
  have he : legs q flag (A.erase i) = 0 := by
    simpa only [legs,hf,↓reduceIte,Nat.add_eq_left] using h
  exact ⟨hf,i,hi,hn,fun j hj hne => legs_zero.mp he _ (mem_erase.mpr ⟨hne,hj⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
