module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss.Step
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! Work backwards from a good shell n. First take the earliest good
shell v within M positions, then its predecessor u, allowing the initial
index i. Thus each block removes more than M positions except at the
initial end, and the gap (u,v) contains no good shell. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss

open Budget

variable {x : ℕ → ℝ} {δ C₀ : ℝ} {M i n u v : ℕ}

structure Block (x : ℕ → ℝ) (δ : ℝ) (M i n u v : ℕ) : Prop where
  lower : i ≤ u
  left : u = i ∨ Good x δ u
  gap : u < v
  middle : Good x δ v
  upper : v ≤ n
  close : n ≤ v + M
  advance : u = i ∨ u + M < n
  empty : ∀ j, u < j → j < v → ¬ Good x δ j

theorem exists_block (hn : Good x δ n) (hin : i < n) (M : ℕ) :
    ∃ u v, Block x δ M i n u v := by
  classical
  let S := (Finset.Ioc i n).filter (fun j => Good x δ j ∧ n ≤ j + M)
  have hS : S.Nonempty :=
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hin, le_rfl⟩, hn, by omega⟩⟩
  let v := S.min' hS
  obtain ⟨hv, hgood, hclose⟩ := Finset.mem_filter.mp (S.min'_mem hS)
  obtain ⟨hiv, hvn⟩ := Finset.mem_Ioc.mp hv
  let T := (Finset.Ico i v).filter (fun j => j = i ∨ Good x δ j)
  have hT : T.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hiv⟩, Or.inl rfl⟩⟩
  let u := T.max' hT
  obtain ⟨hu, hleft⟩ := Finset.mem_filter.mp (T.max'_mem hT)
  obtain ⟨hiu, huv⟩ := Finset.mem_Ico.mp hu
  refine ⟨u, v, hiu, hleft, huv, hgood, hvn, hclose, ?_, ?_⟩
  · refine or_iff_not_imp_left.mpr fun hne => ?_
    by_contra! h
    exact huv.not_ge (S.min'_le u (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hiu.lt_of_ne (Ne.symm hne), huv.le.trans hvn⟩, hleft.resolve_left hne, h⟩))
  · intro j huj hjv hj
    exact huj.not_ge (T.le_max' j (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hiu.trans huj.le, hjv⟩, Or.inr hj⟩))

/-- Inside the gap, stepwise increments are smaller than δ. This also
handles an arbitrarily long first gap starting at a nonrecord. -/
theorem gap_growth (hg : Growth x C₀) (hδ : 0 ≤ δ) (huv : u < v)
    (hgap : ∀ j, u < j → j < v → ¬ Good x δ j) :
    x v - x u ≤ δ * ((v : ℝ) - u) + 2 + C₀ := by
  have h (j : ℕ) (huj : u ≤ j) : j < v → x j - x u ≤ δ * ((j : ℝ) - u) := by
    induction j, huj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      intro hjv
      have hj' : x (j + 1) ≤ x j + δ := by
        by_contra! h'
        exact hgap (j + 1) (by omega) hjv ⟨Nat.succ_pos _, h'.le⟩
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hj', ih (by omega)]
  have hp := h (v - 1) (by omega) (by omega)
  have hl := hg (Nat.sub_le v 1)
  rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one] at hp hl
  linarith only [hp, hl, hδ]

/-- Every block pays the sliding growth constant at most twice. -/
theorem Block.growth (h : Block x δ M i n u v) (hg : Growth x C₀) (hδ : 0 ≤ δ) :
    x n - x u + (2 - δ) * ((v : ℝ) - u) ≤ 2 * ((n : ℝ) - u) + (2 + 2 * C₀) := by
  linarith only [gap_growth hg hδ h.gap h.empty, hg h.upper]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss
