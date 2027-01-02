module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Room
import Mathlib.Tactic.Linarith

/-! Both terminal radii and the exact number of translated centers have a common exponential bound in the logarithmic width. -/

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

theorem width_bound (l : Filter ℕ) (j : ℕ → ℕ) :
    Bounded l (scale j) (fun s => (j s:ℝ)) := by
  refine ⟨1,zero_le_one,.of_forall fun s => ⟨Nat.cast_nonneg _,?_⟩⟩
  rw [exact_window,one_mul]
  linarith only [Real.add_one_le_exp (j s)]

theorem volume (ha : PositiveScale l (scale j)) (hC : 0 ≤ C) (e a d : ℕ) :
    Bounded l (scale j) (fun s =>
      let z := radius (scale j) (e+4) s
      let n := radius (scale j) (e+2) s
      let H := z + j s^2
      C*(1+H)^a*(1+n)^d*(1+(box z).card)) := by
  have hu := bounded_radius ha (e+4)
  have ht := bounded_radius ha (e+2)
  have h₁ := constant ha zero_le_one
  have hH := hu.add ((width_bound l j).pow 2) ha
  have hv := (((constant ha zero_le_two).mul hu).add h₁ ha).pow 3
  simp only [box_card,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  exact (((constant ha hC).mul ((h₁.add hH ha).pow a)).mul ((h₁.add ht ha).pow d)).mul
    (h₁.add hv ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
