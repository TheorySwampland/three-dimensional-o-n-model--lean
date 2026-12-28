module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Definition

/-! Concatenate interior segments of long temperature rows. On the
middle part of each block every fixed forward or backward shift stays
in the same row, eventually. These middle parts have positive upper
density among all indices. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter
open IntegerCharge.Growth
open scoped Topology

def middle : Set ℕ := {n | ∃ s : ℕ, 2 * 8^s ≤ n ∧ n < 4 * 8^s}

theorem middle_dense : IntegerCharge.Growth.Return.Dense middle := by
  classical
  refine ⟨1/2,by norm_num,frequently_atTop.mpr fun m => ?_⟩
  let s := m
  have hs : m ≤ 8^s := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 8))
  refine ⟨4*8^s,by omega,?_⟩
  have hc : 2 * 8^s ≤ History.count middle 0 (4*8^s) := by
    have he : (Finset.Ico (2*8^s) (4*8^s)).card = 2 * 8^s := by
      rw [Nat.card_Ico]
      omega
    rw [← he, History.count]
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,h₂⟩,s,h₁,h₂⟩
  have hh := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at *
  linarith only [hh]

theorem middle_shift (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, k ∈ middle →
      Nat.log 8 (k+d) = Nat.log 8 k ∧ Nat.log 8 (k-d) = Nat.log 8 k := by
  filter_upwards [eventually_ge_atTop (4*d)] with k hk h
  obtain ⟨s,h₁,h₂⟩ := h
  have he : ∀ n : ℕ, 8^s ≤ n → n < 8^(s+1) → Nat.log 8 n = s :=
    fun _ hl hr => Nat.log_eq_of_pow_le_of_lt_pow hl hr
  rw [pow_succ] at he
  exact ⟨(he _ (by omega) (by omega)).trans (he _ (by omega) (by omega)).symm,
    (he _ (by omega) (by omega)).trans (he _ (by omega) (by omega)).symm⟩

theorem block_grows : Tendsto (Nat.log 8) atTop atTop := by
  refine tendsto_atTop.mpr fun s => ?_
  filter_upwards [eventually_ge_atTop (8^s)] with k hk
  exact Nat.le_log_of_pow_le (by decide) hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
