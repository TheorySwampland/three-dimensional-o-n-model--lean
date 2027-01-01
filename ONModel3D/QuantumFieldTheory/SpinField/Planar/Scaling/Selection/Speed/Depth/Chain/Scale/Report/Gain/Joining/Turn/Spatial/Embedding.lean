module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Reynolds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column

/-! Rechoose the embedding on the whole band before taking stationary samples. The transported law, protective frame and exact price remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Critical Reference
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

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def Intertwined : Prop :=
  ∀ (g : Group3) (x : L), rotate sp e g (X.m.embed x) = X.m.embed (turn g x)

theorem Intertwined.embedded (h : Intertwined sp e X) : Embedded sp X := by
  intro x
  exact fixed_coordinates sp e (front sp e X t he) fun g => (h g _).trans
    (congrArg X.m.embed (Subtype.ext (x.property.2 g)))

theorem front_section (h : Intertwined sp e X) (g : Group3) (x : L) :
    Joining.Turn.Same η (Calibration.Symmetry.Cube.push g (X.m.S x))
      (X.m.S (turn g x)) := by
  have hu := Joining.Turn.column sp e X.c (front sp e X t he) (η := η) g (X.m.embed x)
  rw [h] at hu
  exact hu

omit he in
theorem replace_embedding (J : Calibration.High.Reprice.Transport t.result.valid t.result.bound t.gain X)
    (U : L →L[ℝ] κ → ℝ) (hU : ∀ x, X.m.π (X.m.f (U x)) = x)
    (hs : ∀ g x, rotate sp e g (U x) = U (turn g x)) :
    ∃ Y : Calibration.High.Supply κ Q Δ p d u η, Intertwined sp e Y ∧ Embedded sp Y ∧
      Nonempty (Calibration.High.Reprice.Transport t.result.valid t.result.bound t.gain Y) ∧
      Y.F = X.F ∧ Y.N = X.N ∧ Y.k = X.k ∧ Y.m.a = X.m.a := by
  let m' := { X.m with embed := U, project := hU }
  let Y : Calibration.High.Supply κ Q Δ p d u η := { X with m := m' }
  have hi : Intertwined sp e Y := hs
  exact ⟨Y,hi,Intertwined.embedded sp e Y t (J.ends.trans t.book_ends) hi,
    ⟨⟨J.move,J.initial,J.read,J.period,J.long,J.protect,J.ends,J.price⟩⟩,rfl,rfl,rfl,rfl⟩

omit he in
theorem symmetrized (J : Calibration.High.Reprice.Transport t.result.valid t.result.bound t.gain X) :
    ∃ Y : Calibration.High.Supply κ Q Δ p d u η, Intertwined sp e Y ∧ Embedded sp Y ∧
      Nonempty (Calibration.High.Reprice.Transport t.result.valid t.result.bound t.gain Y) ∧
      Y.F = X.F ∧ Y.N = X.N ∧ Y.k = X.k ∧ Y.m.a = X.m.a := by
  let U := symmetrize sp e X.m.embed
  have hturn := target_turn sp e X (synthesis_rotate sp e X t (J.ends.trans t.book_ends)) 0
  have ht (z : κ → ℝ) : target X 0 z = X.m.π (X.m.f z) := by
    change X.m.π ((X.m.t^0) (X.m.i (X.m.π (X.m.f z)))) = _
    rw [pow_zero,one_apply_eq_self,X.m.retract]
  have hU (x : L) : X.m.π (X.m.f (U x)) = x := by
    rw [← ht]
    exact symmetrize_right sp e hturn (fun y => (ht _).trans (X.m.project y)) x
  exact replace_embedding sp e X t J U hU (symmetrize_turn sp e X.m.embed)

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
