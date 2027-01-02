module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! After fixing a polynomial cost, select a duration multiplier that works for every larger fixed multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal

open Filter Reference
open Meet (window PositiveScale)
open Actual.Ancestor.Shift.Scale (radius Bounded bounded_radius constant)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Real (exp)
open Scope (scale exact_window)
variable {l : Filter ℕ} {j : ℕ → ℕ} {C c : ℝ}

theorem threshold {f : ℕ → ℝ} (hf : Bounded l (scale j) f) (hc : 0 < c) (M : ℕ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ᶠ s in l,
      f s*exp (-(c*(D*j s:ℕ))) ≤ exp (-(M:ℝ)*j s) := by
  obtain ⟨u,_,hu⟩ := hf
  obtain ⟨d,hd⟩ := exists_nat_ge ((u+M)/c)
  refine ⟨d,fun D hD => ?_⟩
  have h₁ : u+M ≤ D*c := (div_le_iff₀ hc).mp (hd.trans (Nat.cast_le.mpr hD))
  filter_upwards [hu] with s hs
  refine (mul_le_mul_of_nonneg_right hs.2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,exact_window,Nat.cast_mul]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (j s))]

theorem duration {R S : ℕ → ℕ} (h : Scope.Window l (scale j) R S) (e D : ℕ) :
    ∀ᶠ s in l, D*j s ≤ R s ∧ D*j s ≤ radius (scale j) (e+2) s ∧
      4 ≤ radius (scale j) (e+2) s := by
  filter_upwards [Scope.starts h D,Scope.depth h.live e D,Scope.depth h.live e 1,
    h.live.window_top.eventually_ge_atTop 4] with s ht hn hu hj
  simp only [exact_window,Nat.cast_one,one_mul] at ht hn hu hj
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast ht.le
  · exact_mod_cast hn
  exact_mod_cast hj.trans hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
