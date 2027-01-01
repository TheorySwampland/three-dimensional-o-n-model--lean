module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Screen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All chart costs are counted by the number of microscopic cells.
The normalizer of the full exterior can be arbitrarily large
at any fixed spherical depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m : ℕ} {κ : ℝ} {f : Family (ℕ × ℕ) A ν m}

open Model
open Real (exp)

variable [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} (y : Model f κ) (t : Balance.Track A ρ J b G)
    {j : ℕ} {v : Site} {R : ℕ}

open Stress.Fixed.Construction.Mesh.Root
variable {H d C D M : ℝ} {B : ℕ → ℝ} {k start j' : ℕ}

open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root.Block (region)
variable {p Z : ℝ} {r : ℕ}

open Critical QFTInfra.Foundation
open Planar.Recovery (Cut)
open Planar.Recovery.Cell (Row atom)
open Planar.Recovery.Strong.Mesh (field)
open Shield.Frontier (Bounded)
open Spherical.Pressure (Tower)
open scoped Topology
local notation "axis" => (atTop.curry atTop : Filter (ℕ × ℕ))

def snapshot (i : ℕ × ℕ) (v : Site) (R : ℕ) :=
  let e := y.trial t i
  e.μ.map (Tilt.jointRead e (fun ω => Reading.shift m (y.L i) v ω.1) v R)

theorem snapshot_eq (i : ℕ × ℕ) (h : Extract.Plane (f.rows i) (y.P i) v R) :
    snapshot y t i v R = (y.field t h).joint := rfl

theorem price_volume {h : ℕ} (hr : ((box r).card:ℝ) ≤ C*Energy.volume R)
    (hh : (h:ℝ) ≤ C*Energy.volume R) (hH : H ≤ exp (C*Energy.volume R)) :
    ((3/2:ℝ)^(box r).card * 2) * 6 * boxCost H h ≤
      exp (Energy.volume R * (2*C+12)) := by
  let V := (Energy.volume R:ℝ)
  have hv : 1 ≤ V := by
    unfold V Energy.volume
    exact_mod_cast one_le_pow₀ (by omega : 1 ≤ R+1)
  have h₁ : boxCost H h ≤ exp (C*V) := by
    unfold boxCost
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq]
    exact mul_le_mul hH (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le (Real.exp_pos _).le
  have h₂ : (3/2:ℝ)^(box r).card ≤ exp (C*V) := by
    refine (pow_le_pow_left₀ (by norm_num) (show (3/2:ℝ) ≤ exp 1 by
      linarith only [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_natCast_mul,mul_one]
    exact Real.exp_le_exp.mpr hr
  have h₃ : 2*6 ≤ exp (12*V) := by linarith only [Real.add_one_le_exp (12*V),hv]
  rw [mul_assoc _ (2:ℝ) 6]
  refine (mul_le_mul (mul_le_mul h₂ h₃ (by norm_num) (Real.exp_pos _).le)
    h₁ (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  unfold V
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
