module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Positive

/-! The retained critical record passes the two-copy magnetic test
on the same original wall. Its calibrated vector needs no separate
comparison with a neutral ground state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit

open Critical Filter
open Equator.Rigid (Measured normalizedKernel Growth)
open Equator.Law (dimension)
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Thermal.Dose.Leg (Geometry)
open Thermal.Dose.Recovery (candidate)
open Thermal.Bond (direction width)
open Thermal.Bond.Single
open Barrier.Compact (StrongOn Retained)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {p : Ultrafilter ℕ} {ρ B : ℝ}

theorem measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3) (hB : 0 < B)
    (hm : ∀ᶠ i in p, Retained ν ρ B (u i))
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    ∃ v : Thermal.Bond.Magnetic Q,
      Calibrated g (candidate f Q) (integrableWords_of_limit h.limit) v ∧
      StrongOn hS f h.pos p (fun i => direction ν (width 1 (u i)) 0) v := by
  obtain ⟨P,hΔ⟩ := Angular.profile hν hS hf hw h.cluster
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr (hg.unit hν hS hf h.cluster))
  refine record hν hS hf hw h hk hρ hr hB hm g
    (Angular.on_line hν hS hf hw h.cluster g) ?_
  intro d y hd _ he hn hc _ hR hW
  have hSource := Angular.Response.Critical.source hν hS hf hw h hk hh g hR hW
  exact Angular.Column.measured hν hS hf hw h.cluster P hΔ g hd he hn hc
    (fun _ hs hs' a => hSource.label_zero P hΔ hs hs' a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit
end
