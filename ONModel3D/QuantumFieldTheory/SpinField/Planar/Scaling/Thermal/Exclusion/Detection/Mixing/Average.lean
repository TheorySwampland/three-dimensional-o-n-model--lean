module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Spin

/-! Compute the actual conditional wave of the four-image average.
The averaging is taken before the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Wall (Observable)
open CenterPlane (observed)
open Stiffness.Markov (given)
open Positive.Transfer (plane)
open Positive.Cross (Space wave backward wave_ae)

theorem wave_add (p : ℕ) (X Y : Observable) :
    wave p (X+Y) = wave p X + wave p Y := by
  have h : given Positive.Transfer.law (plane p) (X+Y : Observable) =ᵐ[vacuum]
      given Positive.Transfer.law (plane p) X + given Positive.Transfer.law (plane p) Y :=
    condExp_add (Wall.integrable X) (Wall.integrable Y) _
  apply Lp.ext
  refine (wave_ae p _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [(backward p).quasiMeasurePreserving.ae h,wave_ae p X,wave_ae p Y]
    with σ hi h₁ h₂
  exact hi.trans (congrArg₂ (·+·) h₁.symm h₂.symm)

theorem wave_smul (p : ℕ) (a : ℝ) (X : Observable) :
    wave p (a • X) = a • wave p X := by
  have h : given Positive.Transfer.law (plane p) (a • X : Observable) =ᵐ[vacuum]
      a • given Positive.Transfer.law (plane p) X := condExp_smul ..
  apply Lp.ext
  refine (wave_ae p _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [(backward p).quasiMeasurePreserving.ae h,wave_ae p X] with σ hi he
  exact hi.trans (congrArg (a • ·) he.symm)

theorem wave_average (p : ℕ) (X : Observable) :
    wave p (average X) = (1/4:ℝ) •
      (wave p X + spin (wave p X) + spin (spin (wave p X)) +
        spin (spin (spin (wave p X)))) := by
  have he : average X = (1/4:ℝ) • (X+spun X+spun (spun X)+spun (spun (spun X))) :=
    ContinuousMap.ext fun σ => congrFun (orbit_eq X).symm σ
  rw [he]
  simp only [wave_smul,wave_add,wave_spun]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
