module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# Finite-volume comparison of the inner and outer walls

The exterior test is read on the actual shell of the distant prediction.
Its comparison law is the same finite cube with the small cube removed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {t R : ℕ} {C A : ℝ} {F H : Observable}

theorem split_walls (ht : 0 < t) (hr : 8 * t < R)
    (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4 * t)) (box t) (cubeWall (4 * t)) C)
    (ha : Cost betaChi (box (4 * R) \ box (4 * t)) (box (4 * R) \ box (8 * t))
      (cubeWall (4 * t + 1)) A)
    (hf : IsBoundedObservable F) (hs : DependsOn F (cubeWall t : Set Site))
    (hh : IsBoundedObservable H) (he : DependsOn H (cubeWall R : Set Site)) :
    (∫ σ, |F σ| * |H σ| ∂(freeCube R).toMeasure) ≤
      C * A * (∫ σ, |F σ| ∂(freeCube t).toMeasure) * ∫ σ, |H σ| ∂(outside t R).toMeasure := by
  let X := fun b : Bool => if b then F else H
  let B := fun b : Bool => if b then C else A
  have hX (b : Bool) : IsBoundedObservable (X b) := by
    cases b
    · exact hh
    · exact hf
  have hl (b : Bool) : DependsOn (X b) (face t (4 * R) b : Set Site) := by
    cases b
    · exact he.mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff
        (Critical.Cut.box_subset (by omega)) (Critical.Cut.box_subset (by omega))))
    · exact hs.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hB (b : Bool) : 0 < B b := by cases b <;> simp [B, hA, hC]
  have hcost (b : Bool) :
      Cost betaChi (shell t (4 * R) b) (face t (4 * R) b) (rim t b) (B b) := by
    cases b
    · exact ha
    · exact hc
  have h := (shells ht (m := 4 * R) (by omega)).bounded_estimate
    NonGaussian.Threshold.betaChi_pos.le ⟨0, origin_mem _⟩ hB hcost hX hl
  rw [mul_assoc (C * A)]
  simp only [Fintype.prod_bool] at h
  exact h

theorem wall_fill (he : DependsOn H (cubeWall R : Set Site))
    (σ : SpinConfiguration 2) (η : Pattern 2 (box (R - 1))) :
    H (fillRegion (box (R - 1)) σ η) = H σ := by
  apply he
  intro x hx
  exact dite_eq_right (Finset.mem_sdiff.mp hx).2

theorem update_mul (hf : IsBoundedObservable F) (hh : IsBoundedObservable H)
    (he : DependsOn H (cubeWall R : Set Site)) (σ : SpinConfiguration 2) :
    gibbsAverage (box (R - 1)) (fun τ => F τ * H τ) σ =
      gibbsAverage (box (R - 1)) F σ * H σ := by
  simp only [gibbsAverage_finite hf.1, gibbsAverage_finite (hf.mul hh).1,
    ← integral_patternLaw, wall_fill he, integral_mul_const]

theorem prediction_outer (ht : 0 < t) (hr : 8 * t < R)
    (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4 * t)) (box t) (cubeWall (4 * t)) C)
    (ha : Cost betaChi (box (4 * R) \ box (4 * t)) (box (4 * R) \ box (8 * t))
      (cubeWall (4 * t + 1)) A)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box t : Set Site))
    (hh : IsBoundedObservable H) (he : DependsOn H (cubeWall R : Set Site)) :
    (∫ σ, |gibbsAverage (box (R - 1)) F σ| * |H σ| ∂(freeCube R).toMeasure) ≤
      C * A * prediction F t * ∫ σ, |H σ| ∂(outside t R).toMeasure := by
  let P := gibbsAverage (box (t - 1)) F
  let X := fun ω => P ω * H ω
  have hp : IsBoundedObservable P := hf.gibbsAverage _
  have hx : IsBoundedObservable X := hp.mul hh
  have hi := prediction_le_integral (X := X) (n := R) (by omega) hx.1 (hx.integrable _)
  have hu := gibbsAverage_tower (B := box (t - 1)) (Ω := box (R - 1))
    (Critical.Cut.box_subset (by omega)) hf
  rw [prediction_wall hx.1] at hi
  simp only [X, update_mul hp hh he, P, hu, abs_mul] at hi
  rw [prediction_wall hf.1]
  exact hi.trans (split_walls ht hr hC hA hc ha hp (wall_dependsOn ht hf.1 hs) hh he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
