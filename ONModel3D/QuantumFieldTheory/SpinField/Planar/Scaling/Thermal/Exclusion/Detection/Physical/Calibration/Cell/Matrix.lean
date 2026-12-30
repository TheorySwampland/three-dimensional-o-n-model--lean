module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Algebra
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core.Linear

/-! A finite digit matrix acts on the Haar cylinder flags by its
ordinary columns. Flags at a lesser depth are sums of finer flags. -/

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
open Equator.Loop.Time.Light.Wave (rest restrictBits)

variable {d : Finset Bit}

open Equator.Loop.Time.Light.Edge (digit digit_mul digit_sum)
open Angle (entry_attach entry_flat piece)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (hh : 1 ≤ h)

include hh in
theorem matrix_flag (hs : Within h s) (M : Matrix (Row s) (Row s) ℂ)
    (U : Exterior h) (y : Row s) :
    realPlane hν (digit hν s M) (attach U (flag hs y)) =
      attach U (∑ x : Row s, (M x y).re • flag hs x) := by
  have hp (x : Row s) :
      digit hν s (Matrix.single x y 1) (upright hν (attach U (flat h))) =
        upright hν (attach U (flag hs x)) := by
    rw [← entry_flat hν hh hs x y]
    exact entry_attach hν hh hs x y U _
  refine ext_inner_left ℝ fun v => ?_
  rw [realPlane_inner,← hp y,← mul_apply_eq_comp,← digit_mul,digit_sum,map_sum]
  simp only [_root_.sum_apply,_root_.smul_apply,inner_sum,Complex.re_sum,map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single y]
  · change (⟪upright hν v,(M * Matrix.single y y (1:ℂ) : Matrix (Row s) (Row s) ℂ) x y •
      digit hν s (Matrix.single x y 1) (upright hν (attach U (flat h)))⟫_ℂ).re = _
    rw [Matrix.mul_single_apply_same,mul_one,hp]
    erw [inner_smul_right (upright hν v) _ (M x y)]
    rw [Core.upright_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact (real_inner_smul_right v (attach U (flag hs x)) (M x y).re).symm
  · intro z _ hz
    simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ hz]
  simp

theorem refine_flag (hd : Within h d) (hs : Within h s) (hi : d ⊆ s) (x : Row d) :
    flag hd x = ∑ y : Row s, if restrictBits hi y = x then flag hs y else 0 := by
  let F (y : Row s) := if restrictBits hi y = x then flag hs y else 0
  apply Lp.ext
  filter_upwards [flag_ae hd x,ae_all_iff.mpr (flag_ae hs),
    Lp.coeFn_fun_finsetSum Finset.univ F,Lp.coeFn_zero ℝ 2 (prior (Patch h))] with z hz he hf h₀
  let w : Row s := fun j => Equator.Plane.digit j.val.2 (z (address hs j))
  have hw : z ∈ cell hs w := fun _ => rfl
  have hx : z ∈ cell hd x ↔ restrictBits hi w = x :=
    ⟨fun h' => funext h',fun h' j => congrFun h' j⟩
  change flag hd x z = (∑ y, F y) z
  rw [hz,hf,Finset.sum_eq_single w]
  · by_cases h' : restrictBits hi w = x
    · rw [Set.indicator_of_mem (hx.mpr h'),show F w = flag hs w from ite_eq_left h',
        he,Set.indicator_of_mem hw]
    rw [Set.indicator_of_notMem (mt hx.mp h'),show F w = 0 from ite_eq_right h',h₀]
    rfl
  · intro y _ hy
    unfold F
    split
    · rw [he,Set.indicator_of_notMem (show z ∉ cell hs y from fun hh' => hy (funext hh').symm)]
    exact h₀
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell
end
