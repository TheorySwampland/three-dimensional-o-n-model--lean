module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Bound.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Rescaling a density acts by the same scalar on its reading. The
normalized source for a constant spherical field agrees with the vector
defined by the spherical free energy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical.Interaction (Scales)
open Critical Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Planar.Recovery.Plane (future project)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {Q : FieldLaw 2} {Δ c T A : ℝ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ} {X : Lp ℝ 2 Q.toMeasure}

theorem Upper.smul {d : ℝ} (h : Upper d A F) (hT : 0 ≤ T) :
    Upper d (T*A) (fun x => T * F x) where
  smooth := contDiffOn_const.mul h.smooth
  nonneg x := mul_nonneg hT (h.nonneg x)
  le x := (mul_le_mul_of_nonneg_left (h.le x) hT).trans_eq (mul_assoc _ _ _).symm

theorem DensityReads.smul (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Upper (3-Δ) A F)
    (hX : DensityReads hu (future.indicator F) X) (hT : 0 ≤ T) :
    DensityReads hu (future.indicator fun x => T * F x) (T • X) := by
  refine ⟨T*A,_,(h.smul hT).exhaust,((hX.limit hΔ h.exhaust).const_smul T).congr fun n => ?_⟩
  have he : (h.smul hT).cut n = T • h.cut n := by
    refine SchwartzMap.ext fun x => ?_
    change T * F x * curb n x = T * (F x * curb n x)
    rw [mul_assoc]
  rw [he]
  exact (map_smul (Stack.readLinear hu) T (h.cut n)).symm

theorem Upper.spherical (d : ℝ) (hT : 0 ≤ T) :
    Upper d T (fun x => T * Sphere.weight d x) := by
  simpa only [mul_one] using (Hemisphere.upper d).smul hT

theorem spherical_reads (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hT : 0 ≤ T) :
    DensityReads hu (future.indicator fun x => T * Sphere.weight (3-Δ) x) (T • Sphere.half hu) :=
  (Disk.half_reads hu hΔ).smul hΔ (Hemisphere.upper _) hT

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {z : Spacing → Spacing} {b : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)

include hν hS

theorem prepare_dimension (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ) :
    Δ ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨ha,hb,-,-⟩ := hg.calibrated hν hS hp hQ hd
  exact ⟨by linarith only [ha,hg.gap],by linarith only [hb,hg.gap]⟩

theorem spherical_source (ha : Vanishing b)
    (hl : Tendsto (fun n => law ν S z (b n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hx : MemLp (fun w => exp ((T • Sphere.half hu) w)) 2 Q.toMeasure) :
    fieldSource hx = Sphere.state hu hr hΔ T := by
  have he : expVector hx = Sphere.prepared hu hr hΔ T := by
    refine congrArg (project Q) (Lp.ext ?_)
    filter_upwards [lift_ae hx,Lp.coeFn_smul T (Sphere.half hu),Sphere.wave_ae hu hr hΔ T]
      with w hw h₁ h₂
    rw [hw,h₁,Pi.smul_apply,smul_eq_mul,h₂]
  rw [fieldSource,he,Sphere.norm_prepared hu hr hΔ hν hS ha hl hn,Sphere.state,neg_div,exp_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
