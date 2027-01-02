module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Location.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Location.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Moment.Wall

/-! Use the prescribed menus at every interior wall and the measured raw patterns at the two ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Location

open Network Network.Flow WordJet TreeJet Finset PowerSeries
open Critical (Spacing)
open Flow.Mark (Book)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ}

open Critical Reference
open Relay.Layout (level mark Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Insertion.Radial (Word)

variable {A : Type} [Fintype A] {m N j B n i : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {p : Site}
    (h : Relay.Layout.Context K N j B n p R ρ F b ε r)
    (Q : Model (↥(Relay.Layout.domain m j) → A))
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ)

open Flow.Mark (word)
open Flow.Mark.Book (motion_pattern)
open Flow.Slot (shrinkBy)
open Reconcile.Endpoint (measured)
variable {d a : Spacing} {V : ℕ → Point 2 → Fin 2 → Ω → Direction}

theorem wall [DecidableEq κ] (he : F.ends = b.ends) (d : Spacing) (hi : i < n) :
    Moment.Wall (known F b d r n) (assign F b d r n (measured h f)) (Endpoint.length F)
      b (h.system Q f g) (sphere F d r i) i := by
  refine ⟨fun c => ?_,fun c => ?_,Endpoint.system_inverse h Q f g hi⟩
  · rw [Endpoint.system_inside h Q f g he hi]
    exact front he hi.le c
  rw [Endpoint.system_outside h Q f g he hi.le]
  exact rear he hi.le c

theorem inner (he : F.ends = b.ends) (hi : i ≤ n) (ha : d * Relay.Layout.level F.ratio r i = a)
    (c : Fin F.ends.count) :
    Matches F b d r n V (word Direction (shrinkBy a (F.lowWord c)))
      (Endpoint.read (V i) (F.ends.inner c)) := by
  have hu : F.ends.unit = b.unit := by rw [he]; rfl
  rw [Frame.lowWord,motion_pattern,hu,base ha]
  exact pattern hi (Endpoint.inner_registered he c) (Endpoint.inner_length F c)

theorem outer (he : F.ends = b.ends) (hi : i ≤ n) (ha : d * Relay.Layout.level F.ratio r i = a)
    (c : Fin F.ends.count) :
    Matches F b d r n V (word Direction (shrinkBy a (F.topWord c Frame.unit.2)))
      (Endpoint.read (V i) (F.ends.outer c)) := by
  have hu : F.ends.unit = b.unit := by rw [he]; rfl
  rw [Frame.topWord,motion_pattern,hu]
  change Matches _ _ _ _ _ _ (word Direction ((F.ends.outer c).at b.unit
    (Flow.Mark.Book.motion a Frame.unit))) _
  rw [base ha]
  exact pattern hi (Endpoint.outer_registered he c) (Endpoint.outer_length F c)

theorem top (he : F.ends = b.ends) {l : ℕ} (hi : i+1+l ≤ n)
    (ha : d * Relay.Layout.level F.ratio r i = a) (c : Fin F.ends.count) :
    Matches F b d r n V (word Direction (shrinkBy a (F.topWord c (F.summit F.ratio l))))
      (Endpoint.read (V (i+1+l)) (F.ends.outer c)) := by
  have hu : F.ends.unit = b.unit := by rw [he]; rfl
  rw [Frame.topWord,motion_pattern,hu,upper ha]
  exact pattern hi (Endpoint.outer_registered he c) (Endpoint.outer_length F c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Location
end
