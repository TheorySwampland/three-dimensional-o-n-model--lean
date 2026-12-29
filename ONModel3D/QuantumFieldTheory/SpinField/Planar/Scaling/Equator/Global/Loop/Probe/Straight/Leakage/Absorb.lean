module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Block
import Mathlib.Tactic.Linarith

/-! # Absorbing the angular cost in a shifted linear bound

The integral over the angular tail is increasing with the index.
Averaging the next block therefore bounds its first value. The offset
in the linear majorant is chosen before the iteration starts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {T U : ℕ → ℝ} {C D R : ℝ} {N : ℕ}

private theorem block_average (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hN : 1 ≤ N) (hN' : 24*D ≤ (N:ℝ)) (hR : 0 ≤ R)
    (ht : Monotone T) (hu : ∀ i, 0 ≤ U i)
    (hc : ∀ j : ℕ, N ≤ j → T j ≤ C * ((j:ℝ)+1) + 4 * U j)
    (hs : ∀ m : ℕ, N ≤ m → (∑ j ∈ Finset.range m, U j) ≤ D * (1 + R * ((m:ℝ)+1)))
    (m : ℕ) (hm : N ≤ m) : T m ≤ (2*C + 4*D + R/2) * m := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hN.trans hm
  have hs' : ∑ j ∈ Finset.Ico m (m+m), U j ≤ D * (1 + R * ((m:ℝ)+m+1)) := by
    have hp := hs (m+m) (hm.trans (Nat.le_add_right ..))
    rw [Nat.cast_add] at hp
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      (fun j _ _ => hu j)).trans hp
  have he : (∑ _j ∈ Finset.Ico m (m+m), T m) ≤
      ∑ j ∈ Finset.Ico m (m+m), (C * ((m:ℝ)+m) + 4 * U j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hj,hj'⟩ := Finset.mem_Ico.mp hj
    have hle : (j:ℝ)+1 ≤ (m:ℝ)+m := by exact_mod_cast hj'
    exact (ht hj).trans ((hc j (hm.trans hj)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hle hC) le_rfl))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Nat.card_Ico,
    Nat.add_sub_cancel,nsmul_eq_mul,nsmul_eq_mul,← Finset.mul_sum] at he
  have h₁ := mul_le_mul_of_nonneg_left hm' hD
  have h₂ := mul_le_mul_of_nonneg_left hm' (mul_nonneg hD hR)
  have h₃ := mul_le_mul_of_nonneg_right (hN'.trans (Nat.cast_le.mpr hm))
    (mul_nonneg hR (Nat.cast_nonneg (α := ℝ) m))
  have h₄ := mul_le_mul_of_nonneg_left hm' (mul_nonneg hD (Nat.cast_nonneg (α := ℝ) m))
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hm')
  linarith only [he,hs',h₁,h₂,h₃,h₄]

theorem absorb (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hN : 1 ≤ N) (hN' : 24*D ≤ (N:ℝ))
    (ht : Monotone T) (hu : ∀ i, 0 ≤ U i) (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, T i ≤ B)
    (hc : ∀ j : ℕ, N ≤ j → T j ≤ C * ((j:ℝ)+1) + 4 * U j)
    (hs : ∀ R : ℝ, 0 ≤ R → (∀ i : ℕ, T i ≤ R * ((N:ℝ)+i)) →
      ∀ m : ℕ, N ≤ m → (∑ j ∈ Finset.range m, U j) ≤ D * (1 + R * ((m:ℝ)+1)))
    (i : ℕ) : T i ≤ (4*C + 8*D) * ((N:ℝ)+i) := by
  obtain ⟨B,hB,hB'⟩ := hb
  let K := 4*C + 8*D
  have hK : 0 ≤ K := by unfold K; positivity
  have step (n : ℕ) : ∀ i : ℕ, T i ≤ (K + (1/2:ℝ)^n * B) * ((N:ℝ)+i) := by
    induction n with
    | zero =>
      intro i
      rw [pow_zero,one_mul]
      exact (hB' i).trans ((le_add_of_nonneg_left hK).trans
        (le_mul_of_one_le_right (add_nonneg hK hB)
          (le_add_of_le_of_nonneg (by exact_mod_cast hN) (Nat.cast_nonneg i))))
    | succ n ih =>
      intro i
      have hr : 0 ≤ K + (1/2:ℝ)^n * B := by positivity
      have he := block_average hC hD hN hN' hr ht hu hc (hs _ hr ih) (N+i)
        (Nat.le_add_right ..)
      rw [Nat.cast_add] at he
      refine (ht (Nat.le_add_left i N)).trans (he.trans_eq ?_)
      unfold K
      rw [pow_succ]
      ring
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have hh := (((h₀.mul_const B).const_add K).mul_const ((N:ℝ)+i))
  rw [zero_mul,add_zero] at hh
  exact ge_of_tendsto hh (.of_forall fun n => step n i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
