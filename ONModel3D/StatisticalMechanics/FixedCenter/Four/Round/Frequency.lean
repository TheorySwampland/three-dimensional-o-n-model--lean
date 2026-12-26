module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Input

/-! Induction over the visits bounds every entrance frequency before
using the information estimate of that visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

open Moderate Scan Precise Stage

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T]

namespace Input

variable [Nonempty T] (B : Input N T)

theorem step {i j : Index} (hs : i.val + 1 = j.val)
    (hd : ∀ r ≤ i, B.value r ≤ (B.row r).freq B.u) : B.value j ≤ (B.row j).freq B.u := by
  have ht : Transfer B.α i.val (B.row i) (B.row j) := by
    unfold row
    rw [← hs]
    exact B.form.transfer i
  cases ht with
  | keep h =>
    exact (entrance_mono B.hab B.cont B.valid hs).trans
      ((hd i le_rfl).trans (B.band.toTiny.exp h))
  | lower test cut freq =>
    have hc : B.P.lower i ≤ B.u ^ B.α / 8 := B.band.toTiny.cutoff (r := B.row i) cut
    exact (entrance_tail B.hab B.cont B.valid hs test hc B.cutoff).trans
      ((B.low_tail i (B.moment i hd)).trans (B.band.toTiny.exp freq))
  | detail start range test prob cut freq =>
    have he : i = 0 := Fin.ext start
    subst i
    have hp : B.P.p 0 = B.u ^ (8.8 + 2*B.α) := congrArg (B.u ^ ·) prob
    have hl : B.P.lower 0 = B.u ^ (4.01:ℝ) := congrArg (B.u ^ ·) cut
    have h : Rare B.hab B.H (B.P.p 0) (B.P.lower 0) (B.u^(2*B.α-3.36)) := by
      rw [hp, hl]
      exact B.detail range
    exact (Rare.visit B.cont hs (P := B.P) test h).trans (B.band.toTiny.exp freq)

theorem through (j : Index) : ∀ i ≤ j, B.value i ≤ (B.row i).freq B.u := by
  induction j using Fin.induction with
  | zero =>
    intro i hi
    obtain rfl := le_antisymm hi (Fin.zero_le i)
    have he : (B.row 0).D = 0 := first_freq _
    rw [Row.freq, he, Real.rpow_zero]
    exact weight_le B.cont B.valid (entry_weight B.hab B.cont B.P _)
  | succ j ih =>
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · exact ih i (Fin.le_def.mpr (Nat.le_of_lt_succ (Fin.lt_def.mp hi)))
    · exact B.step (i := j.castSucc) rfl ih

theorem frequency (j : Index) : B.value j ≤ (B.row j).freq B.u := B.through j j le_rfl

theorem moments_at (j : Index) :
    Moments B.hab B.H B.P j B.c B.M ((B.row j).error B.u) := B.moment j (B.through j)

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
