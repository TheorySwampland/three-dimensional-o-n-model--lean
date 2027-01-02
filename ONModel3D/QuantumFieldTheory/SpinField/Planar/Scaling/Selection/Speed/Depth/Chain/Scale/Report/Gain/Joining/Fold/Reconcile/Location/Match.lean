module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Location.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Moment.Word

/-! Calibrate every raw endpoint word at its exact scale. Linearity then calibrates the full surviving and reflected templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Location

open Network Network.Flow Network.Flow.Mark WordJet Finset PowerSeries
open Critical (Spacing)
open Relay.Layout (level)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ}
    {d r : Spacing} {i n : ℕ} {V : ℕ → Point 2 → Fin 2 → Ω → Direction}

abbrev Matches (F : Frame κ) (b : Book κ) (d r : Spacing) (n : ℕ)
    (V : ℕ → Point 2 → Fin 2 → Ω → Direction) :=
  Moment.Matches (known F b d r n) (assign F b d r n V) (Endpoint.length F)

theorem pattern (hi : i ≤ n) {a : Network.Flow.Pattern} (ha : Endpoint.Registered b a)
    (hs : a.size ≤ Endpoint.length F) :
    Matches F b d r n V (word Direction (a.at b.unit (sphere F d r i))) (Endpoint.read (V i) a) := by
  let x (j : Fin a.size) : Index b n :=
    ⟨i,hi,a.point j,(ha j).1,(ha j).2,a.color j⟩
  have hm := Moment.product (V := assign F b d r n V) (ok := known F b d r n)
    (fun j => label F d r (x j)) ((Fintype.card_fin _).trans_le hs) (fun j => ⟨x j,rfl⟩)
  simp only [assigned] at hm
  exact hm

theorem front (he : F.ends = b.ends) (hi : i ≤ n) (a : κ) :
    Matches F b d r n V (b.front Direction (sphere F d r i) a) (Endpoint.front F.ends (V i) a) := by
  have hx : b.front Direction (sphere F d r i) a =
      ∑ k, C (F.ends.right a k) •
        word Direction ((F.ends.inner k).at b.unit (sphere F d r i)) := by
    rw [he,b.front_eq]
    rfl
  rw [hx,Endpoint.front]
  exact Moment.total fun k => (pattern hi (Endpoint.inner_registered he k)
    (Endpoint.inner_length F k)).smul _

theorem rear (he : F.ends = b.ends) (hi : i ≤ n) (a : κ) :
    Matches F b d r n V (b.rear Direction (sphere F d r i) a) (Endpoint.rear F.ends (V i) a) := by
  have hx : b.rear Direction (sphere F d r i) a =
      ∑ k, C (F.ends.left a k) •
        word Direction ((F.ends.outer k).at b.unit (sphere F d r i)) := by
    rw [he,b.rear_eq]
    rfl
  rw [hx,Endpoint.rear]
  exact Moment.total fun k => (pattern hi (Endpoint.outer_registered he k)
    (Endpoint.outer_length F k)).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Location
end
