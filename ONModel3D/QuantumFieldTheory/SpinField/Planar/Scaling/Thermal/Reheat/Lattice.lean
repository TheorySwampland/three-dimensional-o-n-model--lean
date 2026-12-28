module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Higher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Critical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Lattice criterion for the fixed-dose lower mass bound.
The thermal direction and the transport share one critical
experiment. The endpoint dipoles and all the local windows refer
to the original row of a hypothetical vanishing-mass sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian
open Equator.Rigid (SmoothWindow)
open Uniqueness (Realizes)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {Δ : ℝ}

theorem Integral.Same.unique (h : Integral.Same P Q) (hS : IsRawField S)
    (hP : P ∈ Reheat.family S) (hQ : Q ∈ Reheat.family S) : P = Q := by
  obtain ⟨_,hη,_,hc,_,hC,hg⟩ := Length.Remote.growth Current.bounded_twist
  exact h.eq hS hg hη hc hC hP hQ

theorem Axis.Higher.scaling (hh : Axis.Higher P Δ) (hS : IsRawField S)
    (hP : P ∈ Reheat.family S) (hp : ∀ r > (0:ℝ), profile P r = r ^ (-2*Δ)) : Interaction.Scales P Δ := by
  obtain ⟨_,hη,_,hc,_,hC,hg⟩ := Length.Remote.growth Current.bounded_twist
  exact hh.scales hS hg hη hc hC hP hp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : RealTest}
    {e : FieldLaw 2 → ℝ → ℝ} {Z A : FieldLaw 2 → ℝ} {B K H E : ℝ} {w : ℝ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hcrit : Equator.Rigid.Measured ν S p)
    (htrial : ∀ Q ∈ clusterLaws ν S p, ∃ u, ∃ h : Realizes ν S p u Q, Bond.Stationary.Trial h hS)
    (hdose : Dose.Recovery.Plane ν S p (fun e d => d ≤ e))
    (hplane : Plane S e Z B K H E) (hw : SmoothWindow w) (hs : Axis.Strip S w (quotient e) Z)
    (hk : Axis.Kernels S (quotient e) Z) (ht : Axis.TraceTests S (quotient e) Z A)
    (hang : AngularTests S (secant (quotient e) Z))
    (he : Probe.End ν S p hS) (hl : Actual ν S p)

include hν hp hcrit htrial hdose hplane hw hs hk ht hang he hl

theorem Input.of_lattice : Input ν S p hS := by
  obtain ⟨hr,hf⟩ := Dose.Recovery.critical hν hp hcrit htrial hdose
  obtain ⟨_,hη,_,hc,_,hC,hg⟩ := Length.Remote.growth Current.bounded_twist
  exact of_strip hν hS hp hr hf hplane hw hs (hk.powers hS hg hη hc hC)
    ht hang (he.of_recovery hν hp hr) hl

theorem positive_of_lattice : Positive betaChi (Unit.T ν) m := by
  obtain ⟨hr,hf⟩ := Dose.Recovery.critical hν hp hcrit htrial hdose
  obtain ⟨_,hη,_,hc,_,hC,hg⟩ := Length.Remote.growth Current.bounded_twist
  exact positive_of_strip hν hS hp hr hf hplane hw hs (hk.powers hS hg hη hc hC)
    ht hang (he.of_recovery hν hp hr) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
