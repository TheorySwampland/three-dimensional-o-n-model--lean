module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Square.Joint

/-! Pass from polynomial observations to the actual initial readers
with a square-integrable exterior density, also for the projected alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open Network Network.Flow Finset Critical MeasureTheory
open Reference (Reader)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Packet.Field.Symmetry (Covariant)
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass)
open Shield.Spectator.Placed (Observes)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u q v d : ℝ}
    {μ : FieldLaw 2} {D : Set Item}
    (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (R : Mass F v →L[ℝ] ℝ)
    {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    {a : Initial.Layout F u q} {ρ : Group3 →* Equiv.Perm A}

private theorem separate {n : ℕ} (L : Layout F u v n) (ht : Tested R) :
    Separate (F := F) (u := u) (n := n) (fun x => R (L.product θ hA hu x)) := by
  obtain ⟨t,ht⟩ := ht
  simp only [ht]
  exact fun y j => product_tested L θ hA hu y j t

theorem square_initial (ha : Initial.Admissible F θ d) (hr : Initial.Moving.Certified a θ d Y U)
    (hm : Initial.Moving.Bounded q μ) (ht : Tested R) (hZ : MemLp Z 2 μ.toMeasure)
    (hp : products θ hA hu R D μ a ha Z) :
    Observes θ hA hu R D d μ Y U Z := by
  intro n L hl w hw b
  exact Initial.Moving.square_joint ha hr hm b (fun i => (hw i).preserves)
    (separate θ hA hu R L ht) hZ (hp n L hl w hw)

theorem projected_square_initial (ha : Initial.Admissible F θ d)
    (hr : Initial.Moving.Certified a θ d Y U) (hc : Covariant ρ U) (ho : Spherical.SignedLaw μ)
    (hm : Initial.Moving.Bounded q μ) (ht : Tested R) (hZ : MemLp Z 2 μ.toMeasure)
    (hp : products θ hA hu R D μ a ha Z) :
    Observes θ hA hu R D d μ (Initial.Orbit.project ρ Y) U Z := by
  intro n L hl w hw b
  exact Initial.Moving.projected_square_joint ha hr hc ho hm b (fun i => (hw i).preserves)
    (separate θ hA hu R L ht) hZ (hp n L hl w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
