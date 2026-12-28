module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Intrinsic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Resolution
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The crossing and spin inequalities are consequences of
the same measured magnetic law, including the physical spectral
floor. No annulus or scalar direction has been selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

open Bond.Stationary (Tests Detects signal signal_limit detects_iff)
open Equator.Rigid (line normalizedKernel)
open Neutral.Dipole (Profile amplitude)
open Stress Stress.Insertion.Radial
open Crossing (Spectrum)
open Leg (Geometry Magnetic)

open Bond.Stationary (spinLaw)
open Equator.Rigid (Growth Measured)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Realizes ν S p u Q)
include hν hS hp h

theorem standard (hs : Scales Q Δ) (hc : Conformal (Equator.Magnetic.kernel Q) Δ)
    (he : e ≤ 2*Δ) : Tests u h.pos e := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,_,hu,_⟩ := hg.calibrated hν hS hp h.cluster hs
  have hP : spinLaw Q ∈ Reheat.family S :=
    ⟨_,_,_,Bond.Stationary.row hν hS hp h hu⟩
  have hk := Bond.Stationary.kernel hν hS hp h.cluster hu
  have hC : Conformal (Reheat.componentKernel (spinLaw Q)) Δ := by
    rw [hk]
    exact Equator.Rigid.normalized_conformal hc
  obtain ⟨μ,hr,hb,ht⟩ := Infrared.Channel.standard hS hP
    (Bond.Stationary.spin_scales hu hs) (by linarith only [hl,hg.gap]) hC
  rw [hk] at hr
  refine (Bond.Stationary.resolution_iff hν hS hp h hu hs).mpr ⟨μ,hr,hb,?_⟩
  exact ht.mono fun _ hx => he.trans hx

theorem sector (hw : Measured ν S p) : Tests u h.pos 0 := by
  obtain ⟨_,hs,hc⟩ := hw.primary hν hS hp h.cluster
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hl := (hg.calibrated hν hS hp h.cluster hs).1
  exact standard hν hS hp h hs hc (by linarith only [hl,hg.gap])

theorem detection (hw : Measured ν S p) :
    0 < ratio u h.pos ∧ Detects u h.pos (ratio u h.pos) ∧
    ∀ k, Detects u h.pos k → k = ratio u h.pos :=
  unique hν hS hp h hw (sector hν hS hp h hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
