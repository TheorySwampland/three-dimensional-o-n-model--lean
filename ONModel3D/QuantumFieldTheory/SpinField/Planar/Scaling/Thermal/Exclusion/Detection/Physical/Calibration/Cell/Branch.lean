module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Splice

/-! Split a measurable rectangular cell into its exterior flag and
its interior wave, using the Haar isometry on the full square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion.Detection.Positive (prior)
open Positive.Disk (Exterior anchor extension attach attach_inner coupling)
open Positive.Disk.Split (Mask Rim Core Outer Space Ensemble combine Operator actual inside)
open Positive.Rank (Patch)
open Positive.Cross.Plane (State)
open FixedCenter.Large.Projection (lift inner_lift)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped Classical InnerProductSpace Topology

variable {h : ℕ} {S : Mask h}


open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row in_area)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate)
open Positive.Disk.Split (separate)
open Angle (Within exchange address cell slide)

variable {s : Finset Bit} {x y : Row s}


open Angle (flag flag_ae flat flat_ae sum_flag)
open Positive.Disk.Split (split split_lift_ae slice)
open Equator.Loop.Time.Light.Wave (rest restrictBits)
open Planar.Recovery.Plane.Hole.Assembly (divide divide_apply divide_hole divide_rest)

variable {d : Finset Bit}

theorem split_eq (v : Positive.Square.Space h) (w : Ensemble S)
    (ht : ∀ᵐ z ∂prior (Rim S), ∀ᵐ u ∂prior (Core S), w z u = v ((separate S).symm (z,u))) :
    split S v = w := by
  refine ext_inner_left ℝ fun g => ?_
  obtain ⟨f,rfl⟩ := Positive.Disk.Split.onto S g
  refine Positive.dense.induction_on
    (p := fun f => ⟪split S f,split S v⟫_ℝ = ⟪split S f,w⟫_ℝ)
    f (isClosed_eq (by fun_prop) (by fun_prop)) fun j => ?_
  rw [(split S).inner_map_map,L2.inner_def,L2.inner_def]
  have he : ⇑(lift j) =ᵐ[prior (Patch h)] j := ContinuousMap.coeFn_toLp _ _
  have hx : (fun y => ⟪(lift j) y,v y⟫_ℝ) =ᵐ[prior (Patch h)] (fun y => j y * v y) := by
    filter_upwards [he] with y hy
    rw [Real.inner_apply,hy]
  rw [integral_congr_ae hx,Core.split_integral S ((L2.integrable_inner (𝕜 := ℝ) (lift j) v).congr hx)]
  refine integral_congr_ae ?_
  filter_upwards [ht,split_lift_ae S j] with z hz h'
  rw [h',L2.inner_def]
  have hj : ⇑(lift (slice S j z)) =ᵐ[prior (Core S)] (slice S j z) := ContinuousMap.coeFn_toLp _ _
  refine integral_congr_ae ?_
  filter_upwards [hz,hj] with u hu hju
  rw [Real.inner_apply,hju,hu]
  rfl

theorem split_flag (hs : Within h s) (x : Row s)
    (A : Set (Outer S)) (B : Set (Positive.Config (Core S))) (ha : MeasurableSet A)
    (hb : MeasurableSet B)
    (ht : ∀ v, v ∈ cell hs x ↔ (separate S v).1 ∈ A ∧ (separate S v).2 ∈ B) :
    ⇑(split S (flag hs x)) =ᵐ[prior (Rim S)] A.indicator
      (fun _ => indicatorConstLp 2 hb (measure_ne_top _ _) (1:ℝ)) := by
  let u : Space S := indicatorConstLp 2 hb (measure_ne_top _ _) (1:ℝ)
  let w : Ensemble S := indicatorConstLp 2 ha (measure_ne_top _ _) u
  have hw : ⇑w =ᵐ[prior (Rim S)] A.indicator (fun _ => u) :=
    indicatorConstLp_coeFn (hs := ha) (hμs := measure_ne_top _ _)
  refine EventuallyEq.trans ?_ hw
  refine Filter.EventuallyEq.of_eq (congrArg (fun w : Ensemble S => ⇑w) (split_eq (flag hs x) w ?_))
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Patch h => Spin 2) S
  have hm : MeasurePreserving e.symm
      ((prior (Rim S)).prod (prior (Core S))) (prior (Patch h)) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ => sphereLaw 2) S).symm
  have hcell := Measure.ae_ae_of_ae_prod (hm.quasiMeasurePreserving.ae (flag_ae hs x))
  have hu : ⇑u =ᵐ[prior (Core S)] B.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn (hs := hb) (hμs := measure_ne_top _ _)
  filter_upwards [hw,hcell] with z hz hv
  rw [hz]
  by_cases hza : z ∈ A
  · rw [Set.indicator_of_mem hza]
    filter_upwards [hu,hv] with y hy hy'
    change flag hs x ((separate S).symm (z,y)) =
      (cell hs x).indicator (fun _ => (1:ℝ)) ((separate S).symm (z,y)) at hy'
    rw [hy,hy']
    simp only [Set.indicator,ht,Homeomorph.apply_symm_apply,hza,true_and]
  rw [Set.indicator_of_notMem hza]
  filter_upwards [Lp.coeFn_zero ℝ 2 (prior (Core S)),hv] with y hy hy'
  change flag hs x ((separate S).symm (z,y)) =
    (cell hs x).indicator (fun _ => (1:ℝ)) ((separate S).symm (z,y)) at hy'
  rw [hy,hy']
  simp [Set.indicator,ht,hza]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell
end
