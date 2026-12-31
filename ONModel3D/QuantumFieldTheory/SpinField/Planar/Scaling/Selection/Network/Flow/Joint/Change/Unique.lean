module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Simple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Stage

/-! At the measured reference law, the actual jet recurrence is
simple for every positive power of the table period. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Critical
open Equator.Rigid (normalizedKernel)
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector fixed fixedEigen)
open Letter.Period Letter.Period.Magnetic
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open Slot (Room Placement Local table)
open Mark (Trace Linked gram panel)
open scoped Matrix Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {s : Spectrum Q Δ} {r : ℕ}
    {κ τ : Type} [Fintype κ] [Fintype τ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis τ ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {F : Frame κ} {N : Tuning κ} {k : Kit κ}
    (A : Calibration s e u y F N k f g D)
    (hm : Slice (fixed s.system s.orthogonal) (radial (normalizedKernel Q) Δ F.ratio.val)
      f g (Invariant.fold s e u) (Invariant.spread s e u))
    {q : ℝ} {w : Wide} (h : Room F q w (F.ratio.val^3)) (p : Placement F q)
    {ι : Type} [Fintype ι] [DecidableEq ι] {x : (ι → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice (table A) w.width)
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)

local notation "Q₀" => Separated.Quotient Z M

set_option maxHeartbeats 1400000 in
include hm h hx hx₀ in
theorem simple {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {B : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Q₀) F L (B y) = y} {O : Family} {U : Local F q → Mark.Space Q₀}
    {φ : Mark.Space Q₀ →ₗ[Q₀] Q₀}
    (hb : Linked (J := Q₀) L p (panel (J := Q₀) F L B hd)
      ((Trace.jet Z M).diagram (table A) w x) U O φ) {d : ℕ} (hp : d ≠ 0) :
    let b := weightedPanel (R := Q₀) (panel (J := Q₀) F L B hd) (F.ratio.val^3)
    let Y := kernelMatrix (R := Q₀) b (realArray Z M (Invariant.fold s e u))
      (realArray Z M (Invariant.spread s e u))
    Pole.Simple (fun n => Pole.realMatrix (J := Q₀) (Separated.residue hz) (Y n))
      (Pole.realMatrix (J := Q₀) (Separated.residue hz) (realArray Z M A.data.project)) d := by
  intro b Y
  have he (n) : Pole.realMatrix (J := Q₀) (Separated.residue hz) (Y n) =
      Channel.coefficient (F.ratio.val^3 • hm.step) hm.inner hm.outer (hm.dual D) n :=
    kernel_base A.valid A.control.inverse A.solution A.fold A.spread (hm.coefficient A.control)
      h p hx hx₀ Z M hz A.valid.paid hb n
  rw [funext he,real_projection]
  exact calibrated_simple s e u y A hm hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
