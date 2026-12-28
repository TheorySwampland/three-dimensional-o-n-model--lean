module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Strip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The mass test with the explicit strip experiment on heated
laws. The same physical frequency window is used at every temperature
and at both ends of the orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian
open Equator.Rigid (SmoothWindow)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {e : FieldLaw 2 → ℝ → ℝ} {Z A : FieldLaw 2 → ℝ} {B K H E : ℝ} {w : ℝ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p)
    (hflow : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Dose.Transport.Flow ν k C)
    (hplane : Plane S e Z B K H E) (hw : SmoothWindow w) (hs : Axis.Strip S w (quotient e) Z)
    (hpow : Axis.Powers S (quotient e) Z) (ht : Axis.TraceTests S (quotient e) Z A)
    (hang : AngularTests S (secant (quotient e) Z))
    (hends : EndpointTests ν S p hS) (hlocal : Actual ν S p)

include hν hp hr hflow hplane hw hs hpow ht hang hends hlocal

theorem Input.of_strip : Input ν S p hS := by
  obtain ⟨_,hη,_,hc,_,hC,hg⟩ := Length.Remote.growth Current.bounded_twist
  exact of_flow hν hS hp hr hflow hplane
    (Axis.strip_reading hS hg hη hc hC hw hs hpow ht) hang hends hlocal

theorem positive_of_strip : Positive betaChi (Unit.T ν) m := by
  obtain ⟨_,hη,_,hc,_,hC,hg⟩ := Length.Remote.growth Current.bounded_twist
  exact positive_of_flow hν hS hp hr hflow hplane
    (Axis.strip_reading hS hg hη hc hC hw hs hpow ht) hang hends hlocal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
