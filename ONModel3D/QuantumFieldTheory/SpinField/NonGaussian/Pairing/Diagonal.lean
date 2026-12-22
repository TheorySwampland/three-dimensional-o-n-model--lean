module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Sum

/-! On a repeated reading the contraction satisfies the centered Gaussian
moment recurrence, with the same coefficient as the scalar Lee–Yang test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Finset

/-- The moments with prescribed second moment, including the degenerate case. -/
def diagonal (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1 : ℝ) * v * diagonal v n

theorem pairSum_const {ι : Type} [LinearOrder ι] (v : ℝ) (s : Finset ι) :
    pairSum (fun _ _ => v) s = diagonal v s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hs
    · simp [h0,diagonal]
    have hi := s.min'_mem hs
    rw [pairSum_step _ hi s.min'_le]
    have hcard := card_erase_of_mem hi
    have hp := card_pos.mpr hs
    rcases h : s.card with _ | n
    · omega
    cases n with
    | zero =>
      have he : s.erase (s.min' hs) = ∅ := card_eq_zero.mp (by omega)
      rw [he, sum_empty,diagonal]
    | succ n =>
      have ht (j : ι) (hj : j ∈ s.erase (s.min' hs)) :
          pairSum (fun _ _ => v) ((s.erase (s.min' hs)).erase j) = diagonal v n := by
        rw [ih _ (erase_pair_ssubset hi j),card_erase_of_mem hj,show (s.erase (s.min' hs)).card - 1 = n by omega]
      rw [sum_congr rfl (fun j hj => congrArg (v * ·) (ht j hj)),sum_const,nsmul_eq_mul,
        show (s.erase (s.min' hs)).card = n + 1 by omega, Nat.cast_add,Nat.cast_one,diagonal,mul_assoc]

theorem diagonal_even (v : ℝ) (k : ℕ) :
    diagonal v (2*k) = ((2*k).factorial : ℝ) / (2^k * k.factorial) * v^k := by
  induction k with
  | zero => simp [diagonal]
  | succ k ih =>
    rw [Nat.mul_succ,diagonal,ih,Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),
      Nat.factorial_succ k,pow_succ (2 : ℝ),pow_succ v]
    push_cast
    field_simp
    ring

theorem diagonal_odd (v : ℝ) (k : ℕ) : diagonal v (2*k+1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,diagonal,ih,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
