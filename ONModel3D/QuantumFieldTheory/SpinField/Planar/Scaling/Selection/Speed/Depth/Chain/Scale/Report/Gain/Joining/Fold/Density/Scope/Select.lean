module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Window
import Mathlib.Tactic.Positivity

/-! Select one positive error bound for a uniform family of estimates available at every fixed exponential precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope

open Filter Asymptotics
open Meet (PositiveScale window)
open Actual.Ancestor.Horizon (Wide)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Real (exp)
open scoped Topology

variable {l g : Filter ℕ} {w J a : ℕ → ℝ} {R S j : ℕ → ℕ}
    {b m d P : ℕ}

open scoped Classical

theorem select (ha : PositiveScale l a) (P : ℕ → ℝ → Prop)
    (h : ∀ c ≥ (0:ℝ), ∀ᶠ s in l, P s (exp (-(c*window a s)))) :
    ∃ E : ℕ → ℝ, Rapid l a E ∧ (∀ s, 0 < E s) ∧ ∀ᶠ s in l, P s (E s) := by
  let q (s n : ℕ) := P s (exp (-(n*window a s)))
  let L (s : ℕ) := Nat.findGreatest (q s) ⌈window a s⌉₊
  refine ⟨fun s => exp (-(L s*window a s)),?_,fun _ => Real.exp_pos _,?_⟩
  · intro c _
    obtain ⟨n,hn⟩ := exists_nat_ge c
    filter_upwards [ha.large,ha.window_top.eventually_ge_atTop n,h n (Nat.cast_nonneg _)]
      with s hl hs he
    have hu : n ≤ L s := Nat.le_findGreatest
      ((Nat.cast_le (α := ℝ)).mp (hs.trans (Nat.le_ceil _))) he
    refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg ?_)⟩
    exact mul_le_mul_of_nonneg_right (hn.trans (Nat.cast_le.mpr hu)) (zero_le_one.trans hl)
  filter_upwards [h (↑(0:ℕ)) (Nat.cast_nonneg _)] with s he
  exact Nat.findGreatest_spec (Nat.zero_le _) (show q s 0 from he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope
end
