module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Delay
import Mathlib.Tactic.Positivity

/-! Every direct and reciprocal price is a polynomial in the sheet radius and layer amplitude. A single exponential allowance therefore suffices on the logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut

open Filter Finset Meet Real
open Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius constant positive)
open scoped Classical

variable {l : Filter ℕ} {a F : ℕ → ℝ} {N : ℕ → ℕ} {k B : ℕ} {δ D : ℝ}

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable (ha : PositiveScale l a) (hN : Bounded l a (fun s => (N s:ℝ))) (hF : Bounded l a F)
include ha hN

theorem boxes : Bounded l a (fun s => ((box (N s)).card:ℝ)) := by
  simp only [box_card,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact (((constant ha zero_le_two).mul hN).add (constant ha zero_le_one) ha).pow 3

include hF

theorem slots (k : ℕ) : Bounded l a (fun s => slot k (N s) (F s)) := by
  have ht := ((constant ha (by norm_num : (0:ℝ) ≤ 4)).mul hN).add
    (constant ha zero_le_one) ha
  exact (constant ha (by positivity : (0:ℝ) ≤ k+1)).mul (ht.mul hF)

theorem field_cost (k : ℕ) : Bounded l a (fun s => mass k (N s) (F s)) := by
  have h₁ := constant ha (zero_le_one : (0:ℝ) ≤ 1)
  have h₄ : Bounded l a (fun s => ((4*N s:ℕ):ℝ)) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    exact (constant ha (by norm_num : (0:ℝ) ≤ 4)).mul hN
  have h₀ := (constant ha (by positivity : (0:ℝ) ≤ k+1)).mul
    (((constant ha (by norm_num : (0:ℝ) ≤ 8)).mul hF).mul ((h₁.add h₄ ha).pow 3))
  exact (Shift.Scale.cost ha h₀ k).add
    (Shift.Scale.cost ha ((boxes ha hN).mul (slots ha hN hF k)) k) ha

theorem tail_cost (k : ℕ) : Bounded l a (fun s => residue k (N s) (F s)) := by
  have h₁ := constant ha (zero_le_one : (0:ℝ) ≤ 1)
  have hw := ((boxes ha hN).add h₁ ha).mul
    ((constant ha (by positivity : (0:ℝ) ≤ k+1)).mul (hF.add hF ha))
  exact (constant ha (Nat.cast_nonneg k)).mul
    (((h₁.add hw ha).pow (k+1)).mul ((constant ha zero_le_two).mul hw))

theorem slot_power (k : ℕ) : Bounded l a
    (fun s => (1+slot k (N s) (F s))^(exponent k)) :=
  ((constant ha zero_le_one).add (slots ha hN hF k) ha).pow _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
