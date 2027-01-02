module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Index

/-! The actual book includes empty padding at the unused end of every label. Each genuine position lies in the common finite set of measured template sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Endpoint

open Network Network.Flow WordJet TreeJet Finset PowerSeries
open Critical (Spacing)
open Flow.Mark (Book)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ}

def length (F : Frame κ) : ℕ :=
  univ.sup fun i : Fin F.ends.count => max (F.ends.inner i).size (F.ends.outer i).size

omit [Fintype κ] in
theorem inner_length (F : Frame κ) (i : Fin F.ends.count) :
    (F.ends.inner i).size ≤ length F :=
  le_trans (le_max_left _ _) (le_sup
    (f := fun k => max (F.ends.inner k).size (F.ends.outer k).size) (mem_univ i))

omit [Fintype κ] in
theorem outer_length (F : Frame κ) (i : Fin F.ends.count) :
    (F.ends.outer i).size ≤ length F :=
  le_trans (le_max_right _ _) (le_sup
    (f := fun k => max (F.ends.inner k).size (F.ends.outer k).size) (mem_univ i))

def Registered (b : Book κ) (u : Network.Flow.Pattern) : Prop :=
  ∀ j, radius (u.point j) ≤ 4 ∧ u.point j ∈ positions b

private theorem member {Y : Type} {x : κ → Y →₀ ℝ} {z : Y} (h : z ∈ Ends.book x) :
    ∃ a, z ∈ (x a).support := by
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
  exact ⟨a,ha⟩

theorem inner_registered (he : F.ends = b.ends) (i : Fin F.ends.count) :
    Registered b (F.ends.inner i) := by
  suffices ∀ e : Ends κ, e = b.ends → ∀ z, Registered b (e.inner z) from this _ he i
  intro e he'
  subst e
  intro z
  change Registered b (Ends.inward b.left b.right ((Fintype.equivFin (Ends.Slot b.left b.right)).symm z))
  generalize (Fintype.equivFin (Ends.Slot b.left b.right)).symm z = u
  cases u with
  | inl w =>
    obtain ⟨a,ha⟩ := member w.property
    exact fun k => ⟨(w.val.property k).2.le.trans (b.small.trans (by norm_num)),
      Relay.Restore.front_mem b a ⟨w.val,ha⟩ k⟩
  | inr w => exact fun k => Fin.elim0 k

theorem outer_registered (he : F.ends = b.ends) (i : Fin F.ends.count) :
    Registered b (F.ends.outer i) := by
  suffices ∀ e : Ends κ, e = b.ends → ∀ z, Registered b (e.outer z) from this _ he i
  intro e he'
  subst e
  intro z
  change Registered b (Ends.outward b.left b.right ((Fintype.equivFin (Ends.Slot b.left b.right)).symm z))
  generalize (Fintype.equivFin (Ends.Slot b.left b.right)).symm z = u
  cases u with
  | inl w => exact fun k => Fin.elim0 k
  | inr w =>
    obtain ⟨a,ha⟩ := member w.property
    exact fun k => ⟨(Network.Flow.Pattern.inverted_high w.val k).2.le,Relay.Restore.rear_mem b a ⟨w.val,ha⟩ k⟩

def read (V : Point 2 → Fin 2 → Ω → Direction) (u : Network.Flow.Pattern) : Ω → Direction :=
  ∏ j, V (u.point j) (u.color j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Endpoint
end
