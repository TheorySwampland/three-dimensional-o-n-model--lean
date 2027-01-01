module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Sheet
import Mathlib.Tactic.Abel

/-! The extra short translates contribute a common exterior factor which cancels during normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m n N L k : ℕ} {D U : Finset Site}
    {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open Update (Layers)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
variable {H : Layers A} {r : ℕ} {a d T : ℝ}
open PowerSeries WordJet WordJet.Refine
open Marginal (energySeries energy_zero energy_succ weight_one)
open Marginal.Correction (stack reciprocal project_inverse weight_bound)
variable {G : ℕ → Layers A}

def limited (n : ℕ) (G : ℕ → Layers A) := fun j => short (n/2) (G j)

def half (G : ℕ → Layers A) (h : n ≤ N) :=
  Marginal.weight G (n/2) ∘ (Meet.Reading.project
    (box_subset ((Nat.div_le_self n 2).trans h)) : Word A N → Word A (n/2))

def outer (G : ℕ → Layers A) (h : n ≤ N) (x : Word A N) :=
  energySeries (limited n G) N x -
    energySeries G (n/2) (Meet.Reading.project (box_subset ((Nat.div_le_self n 2).trans h)) x)

theorem outer_known (h : n ≤ N) (hD : D ⊆ box (n/4))
    (G : ℕ → Layers A) (x y : Word A N) (he : read D x = read D y) :
    outer G h x = outer G h y := by
  ext i
  cases i with
  | zero => simp only [outer,map_sub,coeff_zero_eq_constantCoeff_apply,energy_zero]
  | succ j =>
    simp only [outer,map_sub,energy_succ,limited]
    have ha := short_diff ((Nat.div_le_self n 2).trans h)
      (by omega : 3*(n/4) ≤ 2*(n/2)) hD (G j) he
    exact sub_eq_sub_iff_sub_eq_sub.mpr ha.symm

theorem factor (h : n ≤ N) (G : ℕ → Layers A) (x : Word A N) :
    Marginal.weight (limited n G) N x = half G h x * Shield.tilt (outer G h x) := by
  have hz : constantCoeff (outer G h x) = 0 := by rw [outer,map_sub,energy_zero,energy_zero,sub_zero]
  unfold half
  simp only [Function.comp_apply,Marginal.weight]
  rw [← Shield.tilt_add (energy_zero ..) hz]
  congr 1
  unfold outer
  abel

theorem half_local (G : ℕ → Layers A) (k n : ℕ) : Local k (half G (le_refl n)) := by
  intro i _ x y e
  refine congrArg (coeff i) (congrArg (Marginal.weight G (n/2)) (funext fun j => ?_))
  exact e _ j.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
