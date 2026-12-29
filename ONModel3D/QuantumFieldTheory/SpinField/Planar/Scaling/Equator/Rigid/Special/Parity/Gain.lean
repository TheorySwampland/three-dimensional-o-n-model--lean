module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Critical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Gain

/-! A uniform odd exponent works simultaneously for every stationary
magnetic cluster, before conformal covariance has been established. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Insertion.Radial (Word)
open Stress.Insertion.Radial.Mirror (Gain)
open Endpoint (outerWidth grows)
open Thermal.Dose.Sphere (width grows_width)
open Displacement Displacement.Report
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ q B : ℝ}

theorem gain_of_wall (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Realizes ν S p u Q) (hs : Scales Q Δ) (hu : 0 < line Q 1)
    (hB : 0 < B) (hw : ∀ᶠ r in atTop, WallPower q B r (.axial 0)) :
    Gain (normalizedKernel Q) Δ q := by
  have ht := Current.bounded_twist
  obtain ⟨C,hC,hc⟩ := Insertion.Radial.Mirror.exterior_eventually hν ht
  have hz := Thermal.Dose.Sphere.Scale.controlled hν hS hp ht (Thermal.Dose.Sphere.Scale.axis hu)
  intro a b hb
  obtain ⟨A,hA,ha⟩ := Thermal.Dose.Sphere.Scale.inside hz hν b
  obtain ⟨D,hD,hd⟩ := Thermal.Dose.Sphere.Scale.outside hz hν a
  refine ⟨C * (6 * (B * (1/2:ℝ)^q * A)) * D,by positivity,fun n => ?_⟩
  have hn : Tendsto (fun m : ℕ+ => 2*m.val) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      tendsto_PNat_val_atTop_atTop
  have hl := Thermal.Dose.Sphere.Scale.pairing_limit hν hS hp h hs hu n a b
  refine le_of_tendsto (hl.sub (reflected_limit hν hS hp h hs hu n a b)).abs ?_
  have h₁ := grows_width h
  filter_upwards [h₁.eventually ha,((grows n).comp h₁).eventually hd,(hn.comp h₁).eventually hw,
    ((Insertion.Radial.Mirror.widens n).comp h₁).eventually hc] with m hf hh hw' he
  obtain ⟨F,hf⟩ := hf
  obtain ⟨H,hh⟩ := hh
  exact Insertion.Radial.Mirror.pairing_bound hν hA hC hD n hb hf hh hw' he

theorem gain (hν : IsFreeBoundaryState betaChi ν) :
    ∃ q : ℝ, 2 < q ∧ ∀ {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ},
      IsRawField S → p ≠ 0 → Q ∈ clusterLaws ν S p → Scales Q Δ →
        Gain (normalizedKernel Q) Δ q := by
  have ht := Current.bounded_twist
  have hd := Shell.detects hν ht
  have ha := (Equator.Window.Ramp.Shell.single_free hν).approximation hν ht
  obtain ⟨ε,hε,hε',hm⟩ := Fold.strict hν ht hd
  obtain ⟨A,hA,hc⟩ := Report.control hν ht (by positivity) (by linarith) ha hm
  obtain ⟨B,hB,hb⟩ := Report.wall_power ht hd hA (by positivity) hc
  obtain ⟨_,hg⟩ := Growth.of_twist hν ht
  refine ⟨2+ε,by linarith,?_⟩
  intro S p Q Δ hS hp hQ hs
  obtain ⟨_,h⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  exact gain_of_wall hν hS hp h hs (hg.unit hν hS hp hQ) hB hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity
