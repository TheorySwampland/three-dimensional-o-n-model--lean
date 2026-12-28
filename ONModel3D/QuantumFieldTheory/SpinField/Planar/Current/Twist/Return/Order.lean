module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Positive

/-! At different endpoints the same path sum gives the adjacent
charge inequality. Iteration orders the two physical quotients. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open Current.Field.Trail (full)
open Rotor (extend)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

theorem adjacent (A : V → ℤ) (x i : V) :
    R.read (mark (A + unit x)) * R.read (mark (A - unit i)) ≤
      R.read (mark (A + unit x - unit i)) * R.read (mark A) := by
  have hn : 0 ≤ candidate R i A x 0 full := by
    rw [← (diagonal_sum R i A x 0 full).tsum_eq]
    exact tsum_nonneg fun n => term_nonneg R i n x 0 full (diagonal_nonneg R A)
  change 0 ≤ difference R.graph none (some i) (complete (A+0)) (some x) (extend 1) at hn
  rw [add_zero,difference,pair,pair,← complete_shift,← complete_add,← complete_sub,
    base,Rotor.extend_some,Rotor.extend_some,Pi.one_apply,Pi.one_apply,Real.sqrt_one,
    one_mul,one_mul,one_mul,sub_nonneg] at hn
  change unnormalized R (A + unit x) 1 * unnormalized R (A - unit i) 1 ≤
    unnormalized R (A + unit x - unit i) 1 * unnormalized R A 1 at hn
  simp only [unnormalized_one] at hn
  exact le_of_mul_le_mul_left (by linarith only [hn]) (sq_pos_of_pos (R.Z_pos 1))

theorem adjacent_ratio (hf : ∀ x, 0 < R.f x) (A : V → ℤ) (x i : V) :
    upper R (A + unit x) i ≤ upper R A i ∧ lower R A i ≤ lower R (A + unit x) i := by
  have hp := read_pos R hf
  unfold upper lower
  rw [div_le_div_iff₀ (hp _) (hp _),div_le_div_iff₀ (hp _) (hp _)]
  constructor
  · have ht := adjacent R (A + unit x) i x
    rwa [add_sub_cancel_right,show A + unit x + unit i - unit x = A + unit i by abel] at ht
  · rw [mul_comm]
    exact adjacent R A x i

theorem order_of_step {a b : (V → ℤ) → ℝ}
    (hs : ∀ A x, a (A + unit x) ≤ a A ∧ b A ≤ b (A + unit x))
    (A B : V → ℤ) (h : B ≤ A) : a A ≤ a B ∧ b B ≤ b A := by
  let d (P : V → ℤ) := ∑ x, (P x - B x).toNat
  suffices hu : ∀ n : ℕ, ∀ P, B ≤ P → d P = n → a P ≤ a B ∧ b B ≤ b P from hu _ A h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hp hn
    by_cases he : P = B
    · subst P
      exact ⟨le_rfl,le_rfl⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp he
    have hx' : B x < P x := lt_of_le_of_ne (hp x) (Ne.symm hx)
    have hb : B ≤ P - unit x := by
      intro y
      by_cases hy : y = x
      · subst y
        simp only [Pi.sub_apply,unit,Pi.single_eq_same]
        omega
      · simpa [unit,hy] using hp y
    have hd : d (P - unit x) < n := by
      rw [← hn]
      refine Finset.sum_lt_sum (fun y _ => ?_) ⟨x,Finset.mem_univ _,?_⟩
      · by_cases hy : y = x
        · subst y
          simp only [Pi.sub_apply,unit,Pi.single_eq_same]
          omega
        · simp [unit,hy]
      · simp only [Pi.sub_apply,unit,Pi.single_eq_same]
        omega
    have h1 := ih _ hd _ hb rfl
    have h2 := hs (P - unit x) x
    rw [sub_add_cancel] at h2
    exact ⟨h2.1.trans h1.1,h1.2.trans h2.2⟩

theorem ratio (hf : ∀ x, 0 < R.f x) (A B : V → ℤ) (h : B ≤ A) (i : V) :
    upper R A i ≤ upper R B i ∧ lower R B i ≤ lower R A i :=
  order_of_step (a := fun P => upper R P i) (b := fun P => lower R P i)
    (fun P x => adjacent_ratio R hf P x i) A B h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
