module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RotationMap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Template

/-! Identify the low synthesis from the actual printed endpoint words, even when the weak and strong tables have different tuning parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
set_option maxRecDepth 4096
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Acceleration.Menu (target onto)
open Acceleration (motion motion_read)
open Stress.Insertion.Radial (UnitRadius)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {u d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Calibration.High.Supply κ Q Δ p d u η)

open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Selection.Network.Eliminate (realize_turn)
open Mark.Group.Band (covariant_front)
open Mobius.Table (Outside)
open Coordinate (synth)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {a b C z : ℝ} {r β n : ℕ}
    {u₀ : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    (t : Grade.Template sp e u₀ y a b C β n c₀ d₀ z)
    (he : X.F.ends = t.book.ends)
include he

set_option maxHeartbeats 1200000 in
theorem synthesis :
    X.m.f = synth e (realize e (averaged sp.system sp.orthogonal e c₀) Q Δ) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [X.valid.linear.synth,t.result.valid.linear.synth]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← X.valid.prints.inner i,← t.result.valid.prints.inner i,he.trans t.book_ends.symm]

theorem synthesis_rotate (g : Group3) (x : κ → ℝ) :
    X.m.f (rotate sp e g x) = action sp.system sp.orthogonal g (X.m.f x) := by
  rw [synthesis sp e X t he,rotate_apply,synth,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearMap.comp_apply,realize_turn sp.system sp.orthogonal]
  rfl

theorem front : Mark.Group.Band.Covariant sp e (Mark.column X.F ℝ) := by
  have h := covariant_front sp e ℝ (b := t.book) (c := c₀) rfl
  rw [show t.book.front ℝ Frame.unit = Mark.column X.F ℝ from
    funext (Mark.Book.front_unit (J := ℝ) he)] at h
  exact h

theorem sector_section (j : ℕ) :
    ∃ R : Z →L[ℝ] κ → ℝ, (∀ y, target X j (R y) = includeBand sp y) ∧
      ∀ y, Fixed X.F (R y) := by
  obtain ⟨R,hR,hh⟩ :=
    preimage sp e (target_turn sp e X (synthesis_rotate sp e X t he) j) (onto X j)
  exact ⟨R,hR,fun y => fixed_coordinates sp e (front sp e X t he) fun g => hh g y⟩

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
