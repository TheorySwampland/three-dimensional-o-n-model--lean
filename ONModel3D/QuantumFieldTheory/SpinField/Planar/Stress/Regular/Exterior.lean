module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Separate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Separate

/-!
# An exterior observation in a finite prediction

Cut the two regions inside the actual finite-volume prediction. The
outer factor can depend on the entire exterior annulus. In particular
it need not be supported on the outermost wall.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian StatisticalMechanics
open WallGate (Cost outside)
open WallGate (face rim shells)

namespace SmallWindow

variable {r n : ℕ} {C A : ℝ} {F H : Observable}

private theorem cut_exterior (hr : 0 < r) (hn : 8 * r ≤ 4 * n)
    (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (ha : Cost betaChi (box (4*n) \ box (4*r)) (box (4*n) \ box (8*r)) (cubeWall (4*r+1)) A)
    (hf : IsBoundedObservable F) (hs : DependsOn F (cubeWall r : Set Site))
    (hh : IsBoundedObservable H) (he : DependsOn H (↑(box (4*n) \ box (8*r)) : Set Site)) :
    (∫ σ, |F σ| * |H σ| ∂(freeCube n).toMeasure) ≤
      C * A * (∫ σ, |F σ| ∂(freeCube r).toMeasure) * ∫ σ, |H σ| ∂(outside r n).toMeasure := by
  let X := fun b : Bool => if b then F else H
  let B := fun b : Bool => if b then C else A
  have hX (b : Bool) : IsBoundedObservable (X b) := by cases b <;> assumption
  have hl (b : Bool) : DependsOn (X b) (face r (4*n) b : Set Site) := by
    cases b
    · exact he
    · exact hs.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hB (b : Bool) : 0 < B b := by cases b <;> simp [B, hA, hC]
  have hcost (b : Bool) : Cost betaChi (WallGate.shell r (4*n) b) (face r (4*n) b) (rim r b) (B b) := by
    cases b
    · exact ha
    · exact hc
  have h := (shells hr hn).bounded_estimate NonGaussian.Threshold.betaChi_pos.le
    ⟨0, mem_box_norm.mpr (by simp)⟩ hB hcost hX hl
  rw [mul_assoc (C * A)]
  simp only [Fintype.prod_bool] at h
  exact h

/-- First resample the smaller cube. Only its prediction norm remains,
times the absolute first moment of the exterior test with a free hole. -/
theorem exterior_prediction (hr : 0 < r) (hn : 8 * r ≤ 4 * n)
    (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (ha : Cost betaChi (box (4*n) \ box (4*r)) (box (4*n) \ box (8*r)) (cubeWall (4*r+1)) A)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box r : Set Site))
    (hh : IsBoundedObservable H) (he : DependsOn H (↑(box (4*n) \ box (8*r)) : Set Site)) :
    prediction (F * H) n ≤ C * A * prediction F r * ∫ σ, |H σ| ∂(outside r n).toMeasure := by
  have he' : ∀ σ η, H (fillRegion (box (r - 1)) σ η) = H σ := by
    intro σ η
    refine he fun x hx => ?_
    have hx' : x ∉ box (r - 1) := fun hm =>
      (Finset.mem_sdiff.mp hx).2 (Cut.box_subset (by omega) hm)
    exact dite_eq_right hx'
  have hp := prediction_le_update (k := n) (r := r) (by omega) (by omega) (hf.mul hh)
  simp only [Shell.Arm.multiply hf hh he', abs_mul] at hp
  rw [prediction_wall hf.1]
  exact hp.trans (cut_exterior hr hn hC hA hc ha (hf.gibbsAverage _)
    (wall_dependsOn hr hf.1 hs) hh he)

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
