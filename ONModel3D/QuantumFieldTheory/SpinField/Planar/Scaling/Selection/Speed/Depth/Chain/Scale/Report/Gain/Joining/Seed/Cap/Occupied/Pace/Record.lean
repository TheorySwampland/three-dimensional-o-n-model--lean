module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Replay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Columns
import Mathlib.Tactic.NormNum

/-! Read the central sample as an actual pressure record through the discounter of the original template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Pace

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

open Plane (zeroSample cold)
open Spherical.Projection
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Filter
open scoped Topology Ring

variable {p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u cold} (J : Transport t.result.valid t.result.bound t.gain X)

include J in
theorem record : Coupling.Raw.Record X (zeroSample t cold) X.base := by
  refine ⟨J.period,J.long,J.protect.symm,J.ends.symm,t.book_ends,J.price,?_⟩
  change Flow.value X.F.cost X.F.period_pos
    (X.F.put X.o cold.width (X.F.slice X.o cold.width)) cold.width = _
  rw [← J.initial]
  exact J.read _

variable {M : Registration.Model t.frame} {s : Spacing} {m n : ℕ}

include J in
theorem measurement
    (hc : Registration.Patch.Raw.Configured M 96 s t.gain t.book cold
      (max 1 ‖t.gain.sheet‖) ‖Plane.matrix t‖ Δ)
    (hg : 64*M.guard ≤ t.frame.ratio.val) (hn : (n:ℝ) = X.F.ratio.val^(m+1)) :
    Coupling.Tower.Measurement X sp M 96 s (zeroSample t cold) X.base m n := by
  have hm := Coupling.Tower.measured X sp hc (by norm_num) hg (Coupling.Actual.columns t) hn
  exact hm.self_of_nhds _ (record t J) sp.system.geometry.pair (Coupling.reference_sign sp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Pace
end
