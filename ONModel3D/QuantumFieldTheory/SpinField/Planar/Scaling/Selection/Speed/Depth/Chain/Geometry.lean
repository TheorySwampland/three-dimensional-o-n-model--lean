module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Box
import Mathlib.Tactic.Ring

/-! Geometry of the calibration cubes. A single child is tested in
its local free box. At separation at least one hundred times the
chosen radius multiplier the two prediction walls are disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory StatisticalMechanics
open StatisticalMechanics renaming move → translated
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Prediction (gap gap_le move_inside)
open Thermal.Exclusion.Wall.Prediction (Pin)
open Recovery.Layer.Band.Tree (combine width_combine)
open Recovery.Layer.Match (center_gap pair_bound)
open Selection.Observation.Estimate

variable {ν : State} {α H B : ℝ} {l m R u : ℕ} {F : Observable} {i j : Site}

theorem radius_le (hl : 1 ≤ l) (hu : 100*u ≤ width m) :
    reference l * u ≤ width m * l := by
  rw [mul_comm (reference l)]
  have hs : reference l ≤ 100*l := by unfold reference width; omega
  exact (Nat.mul_le_mul_left u hs).trans
    ((show u*(100*l) = 100*u*l by ring).trans_le (Nat.mul_le_mul_right l hu))

theorem child_box (l : ℕ) (hm : 1 ≤ m) (hi : i ∈ box m)
    (hr : R ≤ reference l ∨ R ≤ width m*l) :
    translated (center 0 l i) (box (4*R)) ⊆ box (4*reference (combine m l)) := by
  have hg : gap 0 (center 0 l i) ≤ width l*m := by
    have he := center_gap 0 l 0 i
    rw [show center 0 l 0 = 0 by simp [center]] at he
    rw [he]
    exact Nat.mul_le_mul_left _ (gap_le.mpr (by rw [Single.origin]; exact hi))
  rw [← Single.origin (box (4*reference (combine m l)))]
  apply move_inside
  have hm' : 2 ≤ width m := by unfold width; omega
  have ha := Nat.mul_le_mul_left (width l) hm'
  have hb := Nat.mul_le_mul_left (width l) (show m ≤ width m by unfold width; omega)
  have hc := Nat.mul_le_mul_left (width m) (show l ≤ width l by unfold width; omega)
  rw [mul_comm (width m) (width l)] at hc
  unfold reference
  rw [width_combine]
  rcases hr with hr | hr
  · unfold reference at hr
    omega
  omega

theorem child_square (hH : 0 < H) (hp : Pin H) (hm : 1 ≤ m) (hi : i ∈ box m)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box l : Set Site)) :
    (∫ σ, F (StatisticalMechanics.shift (center 0 l i) σ)^2
      ∂(freeCube (reference (combine m l))).toMeasure) ≤
      H * ∫ σ, F σ ^ 2 ∂(freeCube (reference l)).toMeasure := by
  have hu : l ≤ reference l := by unfold reference width; omega
  have hsub := hs.mono (Finset.coe_subset.mpr (Cut.box_subset hu))
  have hh := finite_one hH hp (show 1 ≤ reference l by unfold reference width; omega)
    (hf.mul hf) (fun _ _ he => congrArg₂ (· * ·) (hsub he) (hsub he))
    (child_box l hm hi (.inl le_rfl))
  simpa only [← sq,abs_sq] using hh

theorem Residual.pair (h : Residual ν α l F B) (hH : 0 < H) (hp : Pin H)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hi : i ∈ box m) (hj : j ∈ box m)
    (hu : 1 ≤ u) (h₁ : 100*u ≤ width m) (h₂ : 100*u ≤ gap i j) :
    |∫ σ, F (StatisticalMechanics.shift (center 0 l i) σ) *
      F (StatisticalMechanics.shift (center 0 l j) σ)
        ∂(freeCube (reference (combine m l))).toMeasure| ≤
      H^2 * (B * Single.price ν α (reference l) (reference l * u))^2 := by
  let R := reference l * u
  have hr : reference l ≤ R := Nat.le_mul_of_pos_right _ hu
  have hlt : l < reference l := by unfold reference width; omega
  have hx : 16*R < gap (center 0 l i) (center 0 l j) := by
    rw [center_gap,show 16*R = width l*(80*u) by unfold R reference; ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (width_pos _)
  have hR : R ≤ width m*l := radius_le hl h₁
  exact (finite_pair hH hp (by omega : 1 ≤ R) h.continuous (h.localize.mono
    (Finset.coe_subset.mpr (Cut.box_subset (by omega)))) (child_box l hm hi (.inr hR))
    (child_box l hm hj (.inr hR)) hx).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (prediction_nonneg _ _) (h.predict R hr) 2) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
