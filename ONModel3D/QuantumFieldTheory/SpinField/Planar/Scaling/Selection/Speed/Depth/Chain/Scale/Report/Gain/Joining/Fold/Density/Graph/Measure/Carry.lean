module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Products
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Shared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Experiment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the subproduct bound on the original table. The signed price and number of sampled directions each receive one fixed fraction of the allowed exponential loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Reference WordJet PowerSeries Finset
open Lag (replace replace_path replace_constant replace_mul line_zero)
open Arm (Graded)
open Profile (unitSeries unit_graded unit_zero path_mul path_inv path_root)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {R : FormalMultilinearSeries ℝ X X} {f : X → Direction}
    {U V : ℤ → Expansion ℕ A X} {s j k s' j' : ℕ} {P : Profile.Panel A}
    {g : P.Test → X → Direction}

open Reconcile.Rebase (price)
open Real (exp)
variable {x : X} {r : ℕ} {B H ε : ℝ}

variable [Fintype A] {m : ℕ} {K : Channel m A} {z : List Signal.Mark}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}

omit [FiniteDimensional ℝ X] in
theorem joint_nonneg (hb : TreeJet.Baseline U s (-(j:ℤ))) (K : Channel m A)
    (Y : Signal.Mark → ℕ × Finset Site) (mark : Fin 2 → A → ℝ) (z : List Signal.Mark) :
    let P := Survey.panel K Y mark z
    ∀ o ∈ P.atoms, 0 ≤ Profile.base (Profile.test U s (-(j:ℤ)) (P.joint o)) := by
  intro P o _
  rw [Profile.base,Profile.test_zero]
  exact sum_nonneg fun a _ => mul_nonneg (Survey.joint_pos K Y z o a).le (hb.1 _ a).le

theorem carry (h : Aligned (Survey.panel K Y mark z) U s j s' j' k R)
    (hb : TreeJet.Baseline U s (-(j:ℤ))) (hB : 1 ≤ B) (hr : 1 ≤ r)
    (hε : 0 < ε) (hj : j' ≤ 2*j)
    (hc : (directions X k).card ≤ exp (ε/8*j')) (hp : price R k ≤ exp (ε/8*j'))
    (hu : Priced (Survey.panel K Y mark z) U s' j' k r B (ε/8)) :
    Priced (Survey.panel K Y mark z) U s j k r B ε := by
  refine h.priced (joint_nonneg hb K Y mark z) hr hB ?_ hu
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hj
  push_cast at hh
  refine le_trans (mul_le_mul hc (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
    (mul_nonneg (Reconcile.Rebase.positive ..) (Real.exp_pos _).le) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh hε.le,mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
