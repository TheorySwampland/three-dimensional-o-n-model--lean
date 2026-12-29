module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Use the dyadic exponent of the measured magnetic law to recover
the annulus trial. Both predictions and the transverse calibration
are attached to the same pulse chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {a Δ d : ℝ} {X : Pulse} {v : Magnetic Q}

open Dose.Recovery (candidate Window)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f)
include hν hS hf hw

theorem window (h : Uniqueness.Realizes ν S f u Q) (ha : 0 < a) (hx : X.supported a)
    (hp : X.pair.Admissible) (hg : 0 < X.gain)
    (hl : Tendsto (fun m => Outer.predict (1/4) ((X.chain (dimension f Q) (candidate f Q) m).value
      (integrableWords_of_limit h.limit))) atTop (𝓝 v)) (hn : ‖v‖ = 1)
    (ht : Outer.signal (X.chain (dimension f Q) (candidate f Q)) (integrableWords_of_limit h.limit)
      (invariant hν hS h.limit.1) ((1/2:ℝ)^candidate f Q))
    (hr : Barrier.Saturated ν hS f Q (X.chain (dimension f Q) (candidate f Q))) :
    Window h hS := by
  have hs := (hw.primary hν hS hf h.cluster).2.1
  obtain ⟨_,hg'⟩ := Growth.of_twist hν Current.bounded_twist
  have hl' := (hg'.calibrated hν hS hf h.cluster hs).1
  have hc := (Dose.Recovery.spectral hν hS hf hw h.cluster).choose_spec.choose_spec.2.2.1
  have hd : 0 < candidate f Q := by linarith only [hg'.gap,hl',hc]
  obtain ⟨T,hi,ht'⟩ := Outer.wall hν hS hf h hs hd ha hx hp hg hl hn ht hr
  exact ⟨T,ht' h,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
