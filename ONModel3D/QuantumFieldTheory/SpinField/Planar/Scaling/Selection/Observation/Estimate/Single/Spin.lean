module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower

/-! The central spin may be replaced by its prediction on the small
wall. Its response on every larger box is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay (axial_arm eight_leg)
open NonGaussian (betaChi)
open Recovery.Layer.Match (Colors VectorTest response wall first)
open Thermal.Dose (arm)
open Thermal.Exclusion.Wall.Prediction (Pin)

variable {ν : State} {α C H : ℝ} {l d : ℕ}

theorem spin_local (l : ℕ) : VectorTest (box l) spin where
  toColors := spin_vector.colors
  continuous i := (EuclideanSpace.proj i).continuous.comp (continuous_apply 0).subtypeVal
  support i := fun _ _ h => congrArg (fun x : Spin 2 => x.val i)
    (h 0 (WallGate.origin_mem l))

def center (l : ℕ) (i : Fin 2) : Observable := gibbsAverage (box (l-1)) (spin i)

theorem center_local (hl : 1 ≤ l) : VectorTest (box l) (center l) where
  toColors := colors_wall spin_vector.colors (coordinate_bounded 0) _ _
  continuous i := Recovery.Layer.Match.continuous_wall _ _ ((spin_local l).continuous i)
  support i := (wall_dependsOn hl (coordinate_bounded 0 i).1 ((spin_local l).support i)).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)

theorem center_tower (hd : l-1 ≤ d) (i : Fin 2) :
    wall betaChi (box d) (center l i) = wall betaChi (box d) (spin i) :=
  gibbsAverage_tower (Critical.Cut.box_subset hd) (coordinate_bounded 0 i)

theorem center_response (hd : l-1 ≤ d) :
    response betaChi (box d) (center l) = arm betaChi (box d) 0 := by
  have he : spin = Recovery.Layer.Match.magnetic {0} (fun _ => 1) := by
    funext i σ
    simp [Recovery.Layer.Match.magnetic_apply, spin]
  rw [response,first,center_tower hd,he]
  change response betaChi (box d) (Recovery.Layer.Match.magnetic {0} (fun _ => 1)) = _
  rw [Recovery.Layer.Match.magnetic_response]
  simp

theorem center_lower (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d) :
    leg ν d / (64*C) ≤ response betaChi (box d) (center l) := by
  have hc := a.constant_pos
  rw [center_response (by omega)]
  refine le_trans ?_ (axial_arm a.free (by omega : 2*d+1 < 8*d))
  change leg ν d / (64*C) ≤ leg ν (8*d) / 2
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [eight_leg a (hl.trans hd)]

theorem center_upper (a : Growth ν α C) (hH : 0 < H) (hp : Pin H) :
    ∃ B > (0:ℝ), ∀ l : ℕ, 1 ≤ l → ∀ i σ, |center l i σ| ≤ B * leg ν l := by
  let f (j : Fin 5) := arm betaChi (box (j.val-1)) 0 / leg ν j.val
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  have hC := a.constant_pos
  refine ⟨max B (32*H*Real.sqrt C),by positivity,fun l hl i σ => ?_⟩
  refine (Shell.Arm.single (WallGate.origin_mem (l-1)) i σ).trans ?_
  rcases lt_or_ge l 5 with h|h
  · exact (div_le_iff₀ (leg_pos a.free l)).mp
      ((hB (Set.mem_range_self (f := f) ⟨l,h⟩)).trans (le_max_left ..))
  have hk : 0 < l/5 := by omega
  refine (Shell.Arm.estimate a.free (hp _ hk) hH hk (by omega : 5*(l/5) ≤ l)
    (by omega)).trans ?_
  refine (mul_le_mul_of_nonneg_left (magnet_le_leg a hl) (by positivity : 0 ≤ 32*H)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (leg_pos a.free l).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
