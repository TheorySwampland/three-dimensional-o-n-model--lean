module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Dual
import Mathlib.Tactic.Ring

/-! Apply the advance quotation to the paired templates with their common physical basis and real inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Critical
open Network.Eliminate (low Label averaged realize)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Equator.Rigid (normalizedKernel)
open Spherical.Moment (Exchangeable)
open Calibration.Parent.Seed.Orbit (entry_bound)
open scoped Classical

variable {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ} {P : ℝ} [FiniteDimensional ℝ (low Q Δ P)]
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {r : ℕ} {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {a b L : ℝ} {β j : ℕ} {c : κ → Label a b →₀ ℝ}
    {v : κ → Mobius.Table.Outside →₀ ℝ} {price : ℝ}
    (t : Grade.Template sp e q y a b L β j c v price)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Calibration.Parent.Seed.Orbit (Display innerProtection)
open Quote (Demand trim Ready)
open MeasureTheory NonGaussian

def demand (sp : Spectrum Q Δ) (z : Demand sp) : Demand sp :=
  fun t d u U => max
    (reserve t.gain t.book (max 1 ‖t.gain.sheet‖) ‖matrix t‖ Δ (z t d u U))
    (ticket t.gain t.book (max 1 ‖t.gain.sheet‖) ‖matrix t‖ Δ (z t d u U))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w M : ℕ} {U C₀ : ℝ} {B : Display hν S p₀ sp y M w U U C₀}
    (a₀ : Calibration.Parent.Seed.Orbit.Pairing B L)

theorem protection : boundary a₀.t.frame = innerProtection L w := by
  rw [boundary,a₀.t.protect,a₀.t.period,innerProtection]
  ring

theorem bookable (z : Demand sp) (hL : 4096 ≤ L) :
    Covers a₀.t.gain a₀.t.book (max 1 ‖a₀.t.gain.sheet‖) ‖matrix a₀.t‖ Δ (z a₀.t B.d B.u U)
      (demand sp z a₀.t B.d B.u U) := by
  have h := Quote.fitted a₀ hL
  rw [← protection a₀] at h
  exact (covers _ _ _ _ _ _ a₀.t.result.valid.fit a₀.t.book_ends h.1 h.2).mono (le_max_left ..)

theorem funded (z : Demand sp) {M₀ : Spherical.Projection.Registration.Model a₀.t.frame}
    (hc : demand sp z a₀.t B.d B.u U ≤ M₀.cost) :
    ticket a₀.t.gain a₀.t.book (max 1 ‖a₀.t.gain.sheet‖) ‖matrix a₀.t‖ Δ
      (z a₀.t B.d B.u U) ≤ M₀.cost :=
  (le_max_right ..).trans hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
