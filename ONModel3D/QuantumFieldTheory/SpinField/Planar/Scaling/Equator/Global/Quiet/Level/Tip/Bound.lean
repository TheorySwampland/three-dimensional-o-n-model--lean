module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Span
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last charge bounds every earlier drop of the angular table.
Its finiteness passes down to each coarser mesh by the exact four-way
refinement law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set
open Physical (increment)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {κ : ℝ} {m i j : ℕ} {J : ℝ → ℝ}

theorem field_le (J : ℝ → ℝ) (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (m : ℕ) (κ : ℝ) :
    Quiet.field J (increment ξ M) m κ ≤ J κ := by
  rw [Quiet.field,reading]
  exact sub_le_self _ (mul_nonneg zero_le_two
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))

variable (v : Vacuum ξ) (hM : Seamless M) (hr : Round ξ M) (hκ : κ ∈ Ioo (1:ℝ) 2)

include v hM hr hκ

theorem terminal_bound (hm : 0 < m) (hf : terminalCharge ξ M κ (Loop.arc m) ≠ ⊤) :
    J κ - Quiet.field J (increment ξ M) m κ ≤
      16 * m * (terminalCharge ξ M κ (Loop.arc m)).toReal := by
  rw [Quiet.field,reading,sub_sub_cancel]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_card_nsmul _ _ (terminalCharge ξ M κ (Loop.arc m)).toReal fun l hl =>
      prefix_le v hM hr hκ hm hf (Nat.sub_le_sub_right (Finset.mem_Ioc.mp hl).2 _))
    zero_le_two).trans_eq ?_
  rw [Nat.card_Ioc,show 12*m-4*m = 8*m by omega,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem finite_prev (hm : 0 < m)
    (hf : ∀ k, 0 < k → k + 2 ≤ 12*(2*m) → slot ξ M (2*m) k κ ≠ ⊤) :
    ∀ k, 0 < k → k + 2 ≤ 12*m → slot ξ M m k κ ≠ ⊤ := by
  intro k hk hk'
  rw [slot_refine v hM hr hκ hm hk']
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf _ (by omega) (by omega),
    ENNReal.mul_ne_top (by simp) (hf _ (by omega) (by omega))⟩,hf _ (by omega) (by omega)⟩

theorem field_antitone (hji : j ≤ i)
    (hf : ∀ k, 0 < k → k + 2 ≤ 12*(2^i) → slot ξ M (2^i) k κ ≠ ⊤) :
    Quiet.field J (increment ξ M) (2^i) κ ≤ Quiet.field J (increment ξ M) (2^j) κ := by
  induction i,hji using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    have hi : 0 < (2:ℕ)^i := pow_pos two_pos _
    rw [pow_succ'] at hf ⊢
    refine le_trans ?_ (ih (finite_prev v hM hr hκ hi hf))
    rw [← sub_nonneg,field_step v hM hr hκ hi hf]
    exact mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg zero_le_two ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)

theorem field_drop (hji : j ≤ i) (hf : terminalCharge ξ M κ (Loop.arc (2^i)) ≠ ⊤) :
    |Quiet.field J (increment ξ M) (2^j) κ - Quiet.field J (increment ξ M) (2^i) κ| ≤
      16 * ((2^i:ℕ):ℝ) * (terminalCharge ξ M κ (Loop.arc (2^i))).toReal := by
  have hi : 0 < (2:ℕ)^i := pow_pos two_pos _
  rw [abs_of_nonneg (sub_nonneg.mpr (field_antitone v hM hr hκ hji
    (terminal_finite v hM hr hκ hi hf)))]
  exact (sub_le_sub_right (field_le J ξ M (2^j) κ) _).trans (terminal_bound v hM hr hκ hi hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
