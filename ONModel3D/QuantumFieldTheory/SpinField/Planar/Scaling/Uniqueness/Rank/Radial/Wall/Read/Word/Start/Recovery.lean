module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Critical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Saturation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Window

/-! A diverging intrinsic record supplies calibration on every
realization of every magnetic cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Critical Filter
open NonGaussian (betaChi)
open Thermal.Bond (State D width)
open Thermal.Bond.Single
open Barrier.Compact (Retained)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Recovery (candidate)
open Thermal.Dose.Leg (Geometry)
open Outer (calibratedPulse seed)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {ρ K : ℝ} {Q : FieldLaw 2}

theorem saturated_of_cover (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hρ : 0 < ρ) (hρ' : ρ < 3)
    (hK : 0 < K) (hm : ∀ᶠ n in atTop, Retained ν ρ K n)
    (hQ : Q ∈ clusterLaws ν S f) (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    Barrier.Saturated ν hS f Q ((calibratedPulse Q g (candidate f Q) seed).chain
      (dimension f Q) (candidate f Q)) := by
  have hs := (hw.primary hν hS hf hQ).2.1
  apply Unit.saturated hν hS hf hs
  intro u h
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  exact ⟨p,hp,Unit.measured hν hS hf hw h hp hρ hρ' hK
    ((h.strict.tendsto_atTop.eventually hm).filter_mono hp) g⟩

theorem recovers_of_growth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hρ : 11/4 < ρ) (hρ' : ρ < 3)
    (hb : ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto
      (fun i => width 1 (u i) ^ ρ * D ν (width 1 (u i))) atTop atTop) :
    Thermal.Bond.Recovers ν hS f := by
  obtain ⟨K,hK,hm⟩ := cover_measured hν hS hf hw hρ hρ' hb
  exact (Germ.annular hν hS hf hw
    (fun _ hQ g => saturated_of_cover hν hS hf hw (by linarith) hρ' hK hm hQ g)).recovers hν hf hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
