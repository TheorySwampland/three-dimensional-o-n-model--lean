module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Divisor
import Mathlib.Tactic.Linarith

/-! Retain the raw single-site price after the near displacement and the change of visit. The mark depends on the reference length and colour, with no dependence on its location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Critical Finset Network Reference WordJet PowerSeries
open Density.Graph.Measure (Aligned)
open Real (exp)
open Lag.Puncture (original Units)
open Survey (Index)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : ℤ → Expansion ℕ A X} {s j s' j' k m g : ℕ} {K : Channel (width m) A}
    {P : Profile.Panel A} {R : FormalMultilinearSeries ℝ X X} {H : ℝ}
    {w v : List Signal.Mark} {ρ : Spacing} {mark : Fin 2 → A → ℝ} {x : X}

theorem units (h : Aligned P U s j s' j' k R)
    (hp : Reconcile.Transport.Position K g j' ρ w v) (hH : 0 ≤ H) (hj : j' ≤ 2*j)
    (hcost : Rebase.price R k ≤ exp j')
    (hu : ∀ y : X, ‖y‖ ≤ 1 → Units U mark s' j' k y w H)
    (hx : ‖x‖ ≤ 1) :
    Units U mark s j k x v (2*(1+H)) := by
  intro i z
  let l := hp.index.symm i
  have hd := (hp.close l).1
  rw [show hp.index l = i from hp.index.apply_symm_apply i] at hd
  rw [← Substitution.norm_eq (h.original mark (v.get i) z x)]
  have hy : ∀ y : X, ‖y‖ ≤ 1 →
      testNorm k 1 (original mark U s' j' y (v.get i) z) ≤ exp (H*j') := by
    intro y h'
    unfold original
    rw [← hd]
    exact hu y h' l z
  refine (Rebase.bound R (Real.exp_pos _).le hy hx).trans
    ((mul_le_mul_of_nonneg_right hcost (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr hj
  push_cast at h₀
  linarith only [h₀,mul_le_mul_of_nonneg_left h₀ hH]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
