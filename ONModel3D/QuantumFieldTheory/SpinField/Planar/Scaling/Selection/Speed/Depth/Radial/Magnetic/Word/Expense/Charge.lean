module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An odd interior reading loses a magnetic ratio against every nonnegative exterior reading. Its absolute value is measured in the original joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State leg leg_pos)
open Equator.Window.Ramp.Budget.Trial.Relay
open Recovery.Layer.Match (inside inside_read wall)
open Selection.Observation.Estimate.Single (wall_rotate)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : State} {A D : Finset Site} {X : Observable}

variable {o : Site} {d r : ℕ} {K : ℝ} {Y : Observable}

theorem wall_charge (hν : IsFreeBoundaryState betaChi ν) (hr : r ≤ d)
    (h : FirstRate ν o r d K) (hx : IsBoundedObservable X)
    (hd : DependsOn X (StatisticalMechanics.move o (box r) : Set Site))
    (ho : ∀ σ, X (turn (-1) σ) = -X σ) (σ : Ω) :
    |gibbsAverage (StatisticalMechanics.move o (box d)) X σ| ≤
      2 * (K * leg ν d / leg ν r) * gibbsAverage (StatisticalMechanics.move o (box d)) (fun τ => |X τ|) σ := by
  let F := StatisticalMechanics.move o (box r)
  let G := StatisticalMechanics.move o (box d)
  have hi : F ⊆ G := Finset.map_subset_map.mpr (Critical.Cut.box_subset hr)
  have he := h.actual ν hr
  have hn : 0 ≤ gibbsAverage G (fun τ => |X τ|) σ := integral_nonneg fun _ => abs_nonneg _
  rcases le_or_gt (harmonic betaChi ν G F 1) (1/8) with ht|ht
  · have hw := ((FreeReference.full hν G).inside _ hi).window
    exact (odd_update hw hi hx hd ho ht σ).trans
      (mul_le_mul_of_nonneg_right (by linarith only [he]) hn)
  exact abs_integral_le_integral_abs.trans (le_mul_of_one_le_left hn
    (by unfold F G at ht; linarith only [ht,he]))

theorem joint_charge (hν : IsFreeBoundaryState betaChi ν) (hr : r ≤ d)
    (h : FirstRate ν o r d K) (hx : IsBoundedObservable X)
    (hd : DependsOn X (StatisticalMechanics.move o (box r) : Set Site))
    (ho : ∀ σ, X (turn (-1) σ) = -X σ)
    (hy : IsBoundedObservable Y) (hs : DependsOn Y (StatisticalMechanics.move o (box d) : Set Site)ᶜ)
    (hn : ∀ σ, 0 ≤ Y σ) :
    |∫ σ, X σ * Y σ ∂ν.toMeasure| ≤
      2 * (K * leg ν d / leg ν r) * ∫ σ, |X σ| * Y σ ∂ν.toMeasure := by
  have hu := TreeJet.Replace.full hν (StatisticalMechanics.move o (box d))
  rw [hu.exterior hx hy hs,hu.exterior hx.abs hy hs,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _)
    ((((hx.abs.gibbsAverage _).mul hy).integrable _).const_mul _) (.of_forall fun σ => ?_))
  dsimp only
  rw [abs_mul,abs_of_nonneg (hn σ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (wall_charge hν hr h hx hd ho σ) (hn σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
