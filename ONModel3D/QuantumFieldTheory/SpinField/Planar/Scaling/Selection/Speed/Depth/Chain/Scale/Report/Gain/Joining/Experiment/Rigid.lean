module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Synthesis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Template

import Mathlib.Tactic.Abel

/-! Lift the fixed sector through the selected endpoint preimages. On the complementary subspace keep the original embedding and leave all physical data unchanged. -/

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

def Embedded : Prop :=
  ∀ x : Z, Fixed X.F (X.m.embed (includeBand sp x))

theorem embedding :
    ∃ U : L →L[ℝ] κ → ℝ, (∀ y, X.m.π (X.m.f (U y)) = y) ∧
      ∀ x : Z, Fixed X.F (U (includeBand sp x)) := by
  obtain ⟨R,hR,hf⟩ := sector_section sp e X t he 0
  have hy (x : Z) : X.m.π (X.m.f (R x)) = includeBand sp x := by
    have h := hR x
    change X.m.π ((X.m.t^0) (X.m.i (X.m.π (X.m.f (R x))))) = _ at h
    rw [pow_zero,one_apply_eq_self,X.m.retract] at h
    exact h
  refine ⟨R.comp (reduceBand sp) + X.m.embed.comp
    (1-(includeBand sp).comp (reduceBand sp)),fun v => ?_,fun x => ?_⟩
  · simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,_root_.sub_apply,
      one_apply_eq_self]
    rw [map_add,map_add,hy,X.m.project]
    abel
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,_root_.sub_apply,
    one_apply_eq_self,Grade.Fixed.reduce_include,sub_self,map_zero,add_zero]
  exact hf x

omit he in
theorem rigid (J : Calibration.High.Reprice.Transport t.result.valid t.result.bound t.gain X) :
    ∃ Y : Supply κ Q Δ p d u η, Embedded sp Y ∧
      Nonempty (Calibration.High.Reprice.Transport t.result.valid t.result.bound t.gain Y) ∧
      Y.F = X.F := by
  obtain ⟨U,hU,hf⟩ := embedding sp e X t (J.ends.trans t.book_ends)
  let m' := { X.m with embed := U, project := hU }
  let Y : Supply κ Q Δ p d u η := { X with m := m' }
  exact ⟨Y,hf,⟨⟨J.move,J.initial,J.read,J.period,J.long,J.protect,J.ends,J.price⟩⟩,rfl⟩

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
