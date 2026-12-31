module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Simple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Stage

/-! Simplicity of the actual measured jet recurrence at each positive period for a variable auxiliary cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Model

open Joint.Change
open Critical
open Equator.Rigid (normalizedKernel)
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector fixed fixedEigen fixed_closed)
open Letter.Period Letter.Period.Magnetic
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open Slot (Room Placement Local)
open Mark (Trace Linked gram panel)
open scoped Matrix Classical

variable {Q : FieldLaw 2} {Δ p₀ : ℝ} {s : Spectrum Q Δ} {r : ℕ}
    {κ τ : Type} [Fintype κ] [Fintype τ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {e : OrthonormalBasis κ ℝ (low Q Δ p₀)}
    {u : OrthonormalBasis τ ℝ (sector s.system s.orthogonal p₀)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {F : Frame κ} {N : Tuning κ} {k : Kit κ}

variable (A : Grade.Model s e u y F N k f g D)

abbrev table : F.Tables := baseline F.period A.valid.sound F.cost_pos A.bound

theorem calibrated_simple
    (h : Slice (fixed s.system s.orthogonal) (radial (normalizedKernel Q) Δ F.ratio.val)
      f g (Grade.Fixed.fold s e u) (Grade.Fixed.spread s e u)) {p : ℕ} (hp : p ≠ 0) :
    Pole.Simple (Channel.coefficient (F.ratio.val^3 • h.step) h.inner h.outer (h.dual D))
      A.data.project p := by
  let _ : CompleteSpace (fixed s.system s.orthogonal) :=
    (fixed_closed s.system s.orthogonal).completeSpace_coe
  have hb := one_lt_pow₀ F.period_gt F.long_pos
  refine Pole.simple (Grade.Fixed.channel s e u y hb h A.control) hp (periodic s hb h hp) ?_
  have he := A.data.normalized
  rw [A.column] at he
  exact he

variable
    (hm : Slice (fixed s.system s.orthogonal) (radial (normalizedKernel Q) Δ F.ratio.val)
      f g (Grade.Fixed.fold s e u) (Grade.Fixed.spread s e u))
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
    let Y := kernelMatrix (R := Q₀) b (realArray Z M (Grade.Fixed.fold s e u))
      (realArray Z M (Grade.Fixed.spread s e u))
    Pole.Simple (fun n => Pole.realMatrix (J := Q₀) (Separated.residue hz) (Y n))
      (Pole.realMatrix (J := Q₀) (Separated.residue hz) (realArray Z M A.data.project)) d := by
  intro b Y
  have he (n) : Pole.realMatrix (J := Q₀) (Separated.residue hz) (Y n) =
      Channel.coefficient (F.ratio.val^3 • hm.step) hm.inner hm.outer (hm.dual D) n :=
    kernel_base A.valid A.control.inverse A.solution A.fold A.spread (hm.coefficient A.control)
      h p hx hx₀ Z M hz A.valid.paid hb n
  rw [funext he,real_projection]
  exact calibrated_simple A hm hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Model
end
