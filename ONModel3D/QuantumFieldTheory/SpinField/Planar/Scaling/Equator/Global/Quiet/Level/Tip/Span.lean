module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Place
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refine
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One short addition against the entire opposite end of a tube
accounts for every charge in its row, before any finiteness assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set
open Physical (increment)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {κ : ℝ} {m k : ℕ}

/-- The charge of one end of width h against the longest extension
in the angular table, with a common arc of width h. -/
def terminalCharge (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (κ h : ℝ) :=
  span ξ M κ (-h) 0 h (π + π/2 - h)

theorem at_slot (hr : Round ξ M) (hξ : ‖ξ‖ = 1) (hκ : κ ∈ Ioo (1:ℝ) 2) (m k : ℕ) :
    span ξ M κ (-(Loop.arc m)) 0 (k * Loop.arc m) (((k:ℝ)+1) * Loop.arc m) =
      slot ξ M m k κ := by
  refine slot_at hr hξ hκ (k*Loop.arc m/2 - π/2) ?_ ?_ ?_ ?_ <;> ring

variable (v : Vacuum ξ) (hM : Seamless M) (hr : Round ξ M) (hκ : κ ∈ Ioo (1:ℝ) 2)

include v hM hr hκ

theorem span_prefix (hm : 0 < m) (hk : 0 < k) (h : k+2 ≤ 12*m) :
    span ξ M κ (-(Loop.arc m)) 0 (Loop.arc m) (((k:ℝ)+1)*Loop.arc m) =
      ∑ i ∈ Finset.Ioc 0 k, slot ξ M m i κ := by
  induction k,hk using Nat.le_induction with
  | base =>
    simpa using at_slot hr v.unit hκ m 1
  | succ k hk ih =>
    have hb : 0 < Loop.arc m := Loop.Lattice.angle_pos hm
    have hc : Loop.arc m ≤ ((k:ℝ)+1)*Loop.arc m :=
      le_mul_of_one_le_left hb.le (le_add_of_nonneg_left k.cast_nonneg)
    have he : (((↑(k+1 : ℕ):ℝ)+1)*Loop.arc m) - (-(Loop.arc m)) ≤ π + π/2 := by
      linarith only [Quiet.total hm h]
    rw [span_right v hM hκ (e' := ((k:ℝ)+1)*Loop.arc m)
      (neg_nonpos.mpr hb.le) hb.le hc (by push_cast; linarith only [hb]) he,
      ih (by omega),Finset.sum_Ioc_succ_top (Nat.zero_le k),← at_slot hr v.unit hκ m (k+1)]
    push_cast
    rfl

theorem terminal_sum (hm : 0 < m) :
    terminalCharge ξ M κ (Loop.arc m) =
      ∑ i ∈ Finset.Ioc 0 (12*m-2), slot ξ M m i κ := by
  have hp : 2 ≤ 12*m := by omega
  have hw : (m:ℝ) * Loop.arc m = π / 8 := Loop.Lattice.width hm
  rw [terminalCharge,← span_prefix v hM hr hκ hm (by omega : 0 < 12*m-2) (by omega)]
  congr 1
  rw [Nat.cast_sub hp]
  push_cast
  linarith only [hw]

theorem terminal_finite (hm : 0 < m) (hf : terminalCharge ξ M κ (Loop.arc m) ≠ ⊤)
    (k : ℕ) (hk : 0 < k) (ht : k+2 ≤ 12*m) : slot ξ M m k κ ≠ ⊤ := by
  rw [terminal_sum v hM hr hκ hm,ENNReal.sum_ne_top] at hf
  exact hf k (Finset.mem_Ioc.mpr ⟨hk,by omega⟩)

theorem prefix_le (hm : 0 < m) (hf : terminalCharge ξ M κ (Loop.arc m) ≠ ⊤)
    (hk : k ≤ 12*m-2) :
    prefixCost (fun i => increment ξ M m i κ) k ≤
      (terminalCharge ξ M κ (Loop.arc m)).toReal := by
  rw [terminal_sum v hM hr hκ hm] at hf ⊢
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hf),prefixCost]
  simp only [increment_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Ioc.mpr
    ⟨(Finset.mem_Ioc.mp hi).1,(Finset.mem_Ioc.mp hi).2.trans hk⟩)
    (fun _ _ _ => ENNReal.toReal_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
