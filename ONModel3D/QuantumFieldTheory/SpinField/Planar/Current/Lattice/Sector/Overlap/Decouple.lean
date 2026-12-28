module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Separate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Predicting the letters next to a distant spectator

A local letter is first averaged at the wall of its own small cube. One spin
is then bounded by its largest wall mean, and a bond by its first moment in
the small free cube. The other factor stays in a free volume.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Shell (Arm.single)
open Stress.Fixed.Construction.Displacement.Fold (leg)
open Scaling.Thermal.Dose (arm arm_nonneg arm_translate)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {F H X Y : Observable} {D E : Finset Site} {t R q : ℕ} {C A : ℝ} {x y : Site}

/-- A factor unchanged inside the resampled region leaves the average. -/
theorem average_mul (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (he : DependsOn Y {u | u ∉ D}) :
    gibbsAverage D (X * Y) = gibbsAverage D X * Y := by
  have hf (σ : SpinConfiguration 2) (η : Pattern 2 D) : Y (fillRegion D σ η) = Y σ :=
    he fun _ hu => dite_eq_right hu
  have hXY : Measurable (X * Y) := (hX.mul hY).1
  funext σ
  rw [Pi.mul_apply, gibbsAverage_finite hX.1, gibbsAverage_finite hXY]
  simp only [Pi.mul_apply, ← integral_patternLaw, hf, integral_mul_const]

/-- The prediction does not change when one factor is averaged first. -/
theorem prediction_average (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (he : DependsOn Y {u | u ∉ D}) (hD : D ⊆ box (R - 1)) :
    prediction (X * Y) R = prediction (gibbsAverage D X * Y) R := by
  have hXY : IsBoundedObservable (X * Y) := hX.mul hY
  rw [← average_mul hX hY he, prediction_wall hXY.1, prediction_wall (hXY.gibbsAverage D).1,
    gibbsAverage_tower hD hXY]

/-- A letter in the small cube against a factor outside the eightfold cube. -/
theorem prediction_exterior (ht : 0 < t) (hr : 8 * t < R) (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4 * t)) (box t) (cubeWall (4 * t)) C)
    (ha : Cost betaChi (box (4 * R) \ box (4 * t)) (box (4 * R) \ box (8 * t))
      (cubeWall (4 * t + 1)) A)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box t : Set Site))
    (hh : IsBoundedObservable H) (he : DependsOn H (↑(box (4 * R) \ box (8 * t)) : Set Site)) :
    prediction (F * H) R ≤
      C * A * prediction F t * ∫ σ, |H σ| ∂(outside t R).toMeasure := by
  let P := gibbsAverage (box (t - 1)) F
  have hp : IsBoundedObservable P := hf.gibbsAverage _
  have hd : DependsOn P (cubeWall t : Set Site) := wall_dependsOn ht hf.1 hs
  let X := fun b : Bool => if b then P else H
  let B := fun b : Bool => if b then C else A
  have hX (b : Bool) : IsBoundedObservable (X b) := by
    cases b
    · exact hh
    · exact hp
  have hl (b : Bool) : DependsOn (X b) (face t (4 * R) b : Set Site) := by
    cases b
    · exact he
    · exact hd.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hB (b : Bool) : 0 < B b := by cases b <;> simp [B, hA, hC]
  have hcost (b : Bool) :
      Cost betaChi (shell t (4 * R) b) (face t (4 * R) b) (rim t b) (B b) := by
    cases b
    · exact ha
    · exact hc
  have h := (shells ht (m := 4 * R) (by omega)).bounded_estimate
    NonGaussian.Threshold.betaChi_pos.le ⟨0, origin_mem _⟩ hB hcost hX hl
  simp only [Fintype.prod_bool] at h
  have hout : DependsOn H {u | u ∉ box (t - 1)} := he.mono fun u hu hu' =>
    (Finset.mem_sdiff.mp hu).2 (Critical.Cut.box_subset (by omega) hu')
  have hPH : IsBoundedObservable (P * H) := hp.mul hh
  rw [prediction_average hf hh hout (Critical.Cut.box_subset (by omega)), mul_assoc (C * A),
    prediction_wall hf.1]
  refine (prediction_le_integral (X := P * H) (n := R) (by omega) hPH.1
    (hPH.integrable _)).trans ?_
  simp only [Pi.mul_apply, abs_mul]
  exact h

/-- Two spins in separate cubes, next to a factor off both cubes. -/
theorem prediction_spins (hD : move x (box q) ⊆ box (R - 1)) (hE : move y (box q) ⊆ box (R - 1))
    (hd : Disjoint (neighborhood (move x (box q))) (move y (box q))) (hR : 0 < R)
    (hh : IsBoundedObservable H) (h₁ : DependsOn H {u | u ∉ move x (box q)})
    (h₂ : DependsOn H {u | u ∉ move y (box q)}) (i j : Fin 2) :
    prediction (leg i x * leg j y * H) R ≤
      arm betaChi (box q) 0 ^ 2 * ∫ σ, |H σ| ∂(freeCube R).toMeasure := by
  let D := move x (box q)
  let E := move y (box q)
  have hx : IsBoundedObservable (leg i x) := coordinate_bounded x i
  have hy : IsBoundedObservable (leg j y) := coordinate_bounded y j
  have hxD : x ∈ D := Stress.Fixed.Shell.Arm.center x q
  have hyE : y ∈ E := Stress.Fixed.Shell.Arm.center y q
  have hyD : y ∉ D := fun hm => Finset.disjoint_left.mp hd (subset_neighborhood _ hm) hyE
  let U := gibbsAverage D (leg i x)
  let V := gibbsAverage E (leg j y)
  have hU : IsBoundedObservable U := hx.gibbsAverage D
  have hV : IsBoundedObservable V := hy.gibbsAverage E
  have hd₁ : DependsOn (leg j y * H) {u | u ∉ D} := fun σ τ he =>
    congrArg₂ (· * ·) (congrArg (fun s : Spin 2 => s.val j) (he y hyD)) (h₁ he)
  have hxd : DependsOn (leg i x) (D : Set Site) := fun σ τ he =>
    congrArg (fun s : Spin 2 => s.val i) (he x hxD)
  have hUd : DependsOn U {u | u ∉ E} := (gibbsAverage_dependsOn hx.1 hxd D).mono fun u hu hu' => by
    have hn : u ∈ neighborhood D := (Finset.mem_union.mp (Finset.mem_sdiff.mp hu).1).elim
      (fun h => subset_neighborhood D h) id
    exact Finset.disjoint_left.mp hd hn hu'
  have hd₂ : DependsOn (U * H) {u | u ∉ E} := fun σ τ he =>
    congrArg₂ (· * ·) (hUd he) (h₂ he)
  have hUH : IsBoundedObservable (U * H) := hU.mul hh
  have hyH : IsBoundedObservable (leg j y * H) := hy.mul hh
  have e₁ : prediction (leg i x * leg j y * H) R = prediction (V * (U * H)) R := by
    rw [mul_assoc, prediction_average hx hyH hd₁ hD,
      show gibbsAverage D (leg i x) * (leg j y * H) = leg j y * (U * H) from mul_left_comm _ _ _,
      prediction_average hy hUH hd₂ hE]
  have hall : IsBoundedObservable (V * (U * H)) := hV.mul hUH
  have hp := arm_nonneg (β := betaChi) NonGaussian.Threshold.betaChi_pos.le
    (show (0 : Site) ∈ box q from origin_mem q)
  have hu (σ : SpinConfiguration 2) : |U σ| ≤ arm betaChi (box q) 0 := by
    rw [← arm_translate betaChi (box q) x]
    exact Stress.Fixed.Shell.Arm.single hxD i σ
  have hv (σ : SpinConfiguration 2) : |V σ| ≤ arm betaChi (box q) 0 := by
    rw [← arm_translate betaChi (box q) y]
    exact Stress.Fixed.Shell.Arm.single hyE j σ
  rw [e₁, ← integral_const_mul]
  refine (prediction_le_integral (n := R) hR hall.1 (hall.integrable _)).trans ?_
  refine integral_mono (hall.integrable _).abs ((hh.integrable _).abs.const_mul _) fun σ => ?_
  change |V σ * (U σ * H σ)| ≤ arm betaChi (box q) 0 ^ 2 * |H σ|
  rw [abs_mul, abs_mul, ← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hv σ) (hu σ) (abs_nonneg _) hp) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
