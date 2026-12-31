module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Arm
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Inside.Result

/-! The free signs are kept throughout. A pair from the chosen vertex
to the wall must reach the wall by internal bonds. After the wall is
removed, the resulting pair bounds recover the internal arm estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer

open Filter

variable {N : ℕ+} {a j : Fin N} {β h : ℝ}

theorem pinned (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 ≤ h)
    (hs : h = 0 → β ∉ divergenceSet N) (haj : a ≠ j) : Pinned β a j h := by
  intro P
  filter_upwards [strong hN hβ hh hs haj P] with n hn r hr hr' K _ w J hw x hx y hy
  have hu := hn r hr hr' K w J hw x hx
  rw [clamp_eq] at hu ⊢
  exact (le_abs_self _).trans ((Reverse.pair_le hβ.le (barrier_empty hw haj n)
    hw.support x hy).trans hu)

theorem pairs (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 ≤ h)
    (hs : h = 0 → β ∉ divergenceSet N) (haj : a ≠ j) : Pairs β a j h :=
  remove hβ.le haj (pinned hN hβ hh hs haj)

theorem reach (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 ≤ h)
    (hs : h = 0 → β ∉ divergenceSet N) (haj : a ≠ j) : Reach β a j h :=
  Inside.of_pairs hβ.le (pairs hN hβ hh hs haj)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer
