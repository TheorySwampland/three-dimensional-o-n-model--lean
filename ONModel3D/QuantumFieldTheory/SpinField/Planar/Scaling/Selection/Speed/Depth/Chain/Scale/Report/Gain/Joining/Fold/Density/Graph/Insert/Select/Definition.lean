module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Insert.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Region

/-! A root program has the original factors and total absolute
weight. The only words tested against the inserted functional are
its free words. Every other factor uses the original reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Select

open Network Diagram Cut WordJet
open Flow.Mark (Space Book)
open QFTInfra.Foundation (Point radius)
open Contact (Words form code fill)
open Lag.Puncture
open Reconcile.Dynamic (physical)
open scoped Classical

variable {α β : Type} {P Q U : Program α β}

structure Moved (P Q : Program α β) : Prop where
  variation : Q.variation = P.variation
  factors : ∀ i, ∃ j, Q.factors i = P.factors j

theorem Moved.refl (P : Program α β) : Moved P P := ⟨rfl,fun i => ⟨i,rfl⟩⟩

theorem Moved.trans (h : Moved P Q) (g : Moved Q U) : Moved P U := by
  refine ⟨g.variation.trans h.variation,?_⟩
  intro i
  obtain ⟨j,hj⟩ := g.factors i
  obtain ⟨l,hl⟩ := h.factors j
  exact ⟨l,hj.trans hl⟩

theorem Moved.budget {n : ℕ} {V : ℝ} (h : Moved P Q) (hp : P.Budget n V) :
    Q.Budget n V := by
  have hl (R : Program α β) (i : R.I) :
      ((R.factors i).map Cut.length).sum = R.size i + 1 := by
    rw [Program.factors,Multiset.map_cons,Multiset.sum_cons,Program.size,Cut.length]
    omega
  refine ⟨fun i => ?_,h.variation.trans_le hp.signed⟩
  obtain ⟨j,hj⟩ := h.factors i
  have he := hl Q i
  rw [hj,hl] at he
  exact (Nat.succ.inj he.symm).trans_le (hp.count j)

theorem Moved.slots (h : Moved P Q) {R : Slot α β → Prop}
    (hp : ∀ i, ∀ z ∈ P.factors i, R z) : ∀ i, ∀ z ∈ Q.factors i, R z := by
  intro i
  obtain ⟨j,hj⟩ := h.factors i
  rw [hj]
  exact hp j

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}

abbrev Plan (t : F.Tone) := Program (Atom (form t)) (Contact.Gates t)

structure Selected (b : Book κ) (t : F.Tone) (q : Flow.Sphere) (P : Plan t) : Prop where
  moved : Moved (code b t) P
  clear : ∀ i, ∀ j, 4*q.2.val ≤ radius (q.1 - Tile.center (P.free i) j)
  read : ∀ L H : Space Direction →ₗ[Direction] Direction,
    root b L H F q.1 t.val.val =
      Seam.root (fill b t (physical b L t)) (Graph.slots b t (physical b L t) (physical b H t)) P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Select
end
