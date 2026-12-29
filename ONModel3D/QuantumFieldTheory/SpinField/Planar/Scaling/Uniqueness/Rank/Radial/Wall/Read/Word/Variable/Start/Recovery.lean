module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Signal

/-! The moving and fixed dipole applications of the wall calibration
supply the two uses needed to start and recover the intrinsic heat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start

open Critical Filter
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Thermal.Bond (State Magnetic Recovers)
open Thermal.Bond.Single.Barrier.Compact (StrongOn)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Dose.Leg (Geometry)
open Thermal.Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured normalizedKernel)
open scoped Topology

local notation "bounded" => Read.Word.Start.bounded

variable {ν : State} {S : LatticeFamily} {f : RealTest} {ρ ρ' : ℝ}

theorem recovers_of_records (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hρ : 11/4 < ρ) (hρ' : ρ < ρ') (h₃ : ρ' < 3)
    (hA : Advance ν hS f ρ)
    (hCal : ∀ {u r : ℕ → ℕ} {Q : FieldLaw 2} (h : Realizes ν S f u Q)
      {p : Ultrafilter ℕ}, (p : Filter ℕ) ≤ atTop →
      ∀ {s : ℕ} (hs : 0 < s), 8 ≤ s → (∀ i, s ≤ r i) → Tendsto r (p : Filter ℕ) atTop →
      (∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i) →
      ∀ {K : ℝ}, 0 < K → (∀ᶠ i in p, Active ν ρ K ((2:ℝ)^ρ) (r i) (u i) (bounded ν hS f hs)) →
      ∀ g : Geometry (normalizedKernel Q) (dimension f Q), ∃ v : Magnetic Q,
        Unit.Calibrated g (candidate f Q) (integrableWords_of_limit h.limit) v ∧
        StrongOn hS f h.pos p (fun i => Thermal.Bond.Single.Barrier.Compact.Variable.source ν
          (u i) (bounded ν hS f hs)) v) :
    Recovers ν hS f := by
  obtain ⟨s,hs,K,u,r,Q,h₈,hK,h,hsr,hTr,hroom,hD,hActive⟩ := extract hν hS hf hw hρ hA
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have htop : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have g := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  obtain ⟨v,hv,hStrong⟩ := hCal h htop hs h₈ hsr (hTr.mono_left htop)
    (fun L => (hroom L).filter_mono htop) hK (hActive.filter_mono htop) g
  exact recovers_of_calibrated hν hS hf hw h htop hs h₈ hρ hρ' h₃ hD hv hStrong

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start
end
