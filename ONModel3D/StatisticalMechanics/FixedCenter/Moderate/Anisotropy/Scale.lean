module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Input
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Block
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The cubes of dyadic side as the averages of the estimate, and the choice of
their scale, critical-state/work/moderate.md, section three, items 2 and 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open PhaseDiagram
open Domination (block cell cell_injective card_cube carried_block carried_full
  exists_cube_weight size_sq)


theorem card_torus (k : ℕ) : (Fintype.card (DyadicTorus k) : ℝ) = ((2:ℝ) ^ (k + 2)) ^ 3 := by
  simp [ZMod.card]

private theorem block_whole {k : ℕ} (u : DyadicTorus k → ℝ) (x : DyadicTorus k) :
    block (2 ^ (k+2)) u x = (∑ y, u y) / Fintype.card (DyadicTorus k) := by
  have hi : Function.Injective fun v : Fin 3 → Fin (2 ^ (k+2)) => x + cell k fun i => v i :=
    (add_right_injective x).comp (cell_injective le_rfl)
  have hb := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, by simp [ZMod.card]⟩
  rw [block, Function.Bijective.sum_comp hb u, card_torus, div_eq_inv_mul]
  push_cast
  rfl

theorem blockBound : BlockBound := by
  refine ⟨121, by norm_num, fun k i hi => ?_⟩
  have h2 : 0 < 2 ^ i := by positivity
  choose K _ hK using exists_cube_weight (k := k) h2 (Nat.pow_le_pow_right two_pos hi)
  refine ⟨K, fun w => ?_, fun x => ?_⟩
  · obtain ⟨g, hg, hg2⟩ := carried_block w h2
    refine ⟨g, fun f => ?_, hg2.trans ?_⟩
    · simp only [gap, hK]
      exact hg f
    · have h4 : (4:ℝ) ^ i = ((2:ℝ) ^ i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow, size_sq, h4]
      push_cast
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => sq_nonneg _)
      nlinarith [sq_nonneg ((2:ℝ) ^ i)]
  · obtain ⟨g, hg, hg2⟩ := carried_full x hi
    refine ⟨g, fun f => ?_, hg2.trans_eq ?_⟩
    · rw [hK, ← block_whole f x]
      exact hg f
    · rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      norm_num
      ring

/-- A scale at most `2^n` which is comparable to the inverse cube root of `s`, unless this
exceeds `2^n`. -/
theorem exists_scale {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) : ∃ i ≤ n,
    s * 4 ^ i ≤ s ^ (1/3 : ℝ) ∧ 1 / 2 ^ i ≤ 2 * s ^ (1/3 : ℝ) + 1 / (2:ℝ) ^ n := by
  classical
  set q := s ^ (1/3 : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg hs _
  have hq1 : q ≤ 1 := Real.rpow_le_one hs hs1 (by norm_num)
  have hq3 : q ^ 3 = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
    norm_num
  let P (i : ℕ) : Prop := q * 2 ^ i ≤ 1
  have h0 : P 0 := by simpa [P] using hq1
  refine ⟨Nat.findGreatest P n, Nat.findGreatest_le n, ?_, ?_⟩
  · have h1 : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le n) h0
    set i := Nat.findGreatest P n
    have h4 : (4:ℝ) ^ i = ((2:ℝ) ^ i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [← hq3, h4]
    calc q ^ 3 * ((2:ℝ) ^ i) ^ 2 = q * (q * 2 ^ i) ^ 2 := by ring
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h1) hq
      _ = q := mul_one q
  · rcases (Nat.findGreatest_le (P := P) n).eq_or_lt with h | h
    · rw [h]
      linarith
    · have h1 := Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) h
      set i := Nat.findGreatest P n
      have h2 : 1 < q * 2 ^ (i + 1) := not_le.mp h1
      rw [pow_succ] at h2
      have h3 : 1 / (2:ℝ) ^ i ≤ 2 * q := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h5 : 0 ≤ 1 / (2:ℝ) ^ n := by positivity
      linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
