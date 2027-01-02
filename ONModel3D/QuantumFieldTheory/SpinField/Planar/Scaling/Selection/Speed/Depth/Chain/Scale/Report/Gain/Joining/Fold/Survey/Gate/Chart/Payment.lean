module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Room
import Mathlib.Tactic.Choose

/-! Pay for all coarse ancestors once. The union is counted at the common cutoff, using the unused part of the two-width path budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Shield.Layer (Issue Sensor Spot)
open Shield.Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m}
    {o z : Space} {a b : ℝ} {x y : L.Index} {p : Site}

variable {u : MeshScale m} {σ : Sensor L}
    {g : Scene L ℓ N v R o σ} {G : Scene L ℓ M w R z σ}
    {r : Issue L n → Prop} {d k : ℕ}
    {s : Query L n ℓ N v R o} {S : Query L n ℓ M w R z}

open March (Band Zone Visit)
open Mesh (capacity)
open Ledger (Stamp)
open Shield.Tree (expense)
open Raw.Gate (list warning registered)
open Frontier (Layout Batch)
variable {α δ β : ℝ} {m₀ : ℕ}

namespace MeshScale

variable {X Y : Space} {a₀ a₁ D : ℝ} {V U : Finset (Query L n ℓ M w R z)}

variable {I : Type} {S₀ : Finset I} {P : I → Space} {A : I → ℝ}
    {J : I → Finset (Query L n ℓ M w R z)}
open Raw.Gate (Bundle Pick Test cover_card width_sharing merged all_choices)
open Real (exp log)
variable {C e t P₁ : ℝ} {c : Choice R (ranks n R) m₀ α δ β}

def Allowance (u : MeshScale m) (M R : ℕ) (P : I → Space) (A : I → ℝ) (C e : ℝ) :=
  ∀ B : Finset L.Index, (∀ x ∈ B, ∃ i, u.overhead M R (P i) (A i) x) →
    (B.card:ℝ) ≤ C * e

theorem Parcel.payment (c : Choice R (ranks n R) m₀ α δ β)
    (hp : Gaps P A) (hC : 0 < C) (ht : 0 < t)
    (hh : exp e * (t^(-P₁))^S₀.card < 1)
    (he : u.Allowance (L := L) M R P A C e)
    (h : ∀ i ∈ S₀, u.Parcel G r m₀ (P i) (A i) (C*(P₁*log t)) (J i)) :
    (G.bookAt r m₀ (2*R) (S₀.biUnion J)).card ≤
      2 * Scene.dueAt n R m₀ * (S₀.biUnion J).card := by
  let B := G.bookAt r m₀ (2*R) (S₀.biUnion J)
  let F := B.filter fun x => ∃ i, u.overhead M R (P i) (A i) x
  have hf : (F.card:ℝ) ≤ C * e := he F fun _ hx => (mem_filter.mp hx).2
  choose! U hu hv using fun i hi => (h i hi).paid
  rw [card_biUnion (Parcel.disjoint hp h)]
  refine width_sharing (Scene.due_pos c) ?_
    (cover_card ht hC hf (fun i hi => (h i hi).size) hh) hu
  intro x hx
  have hb : x ∈ B := hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  have hv' := hv i hi x (mem_biUnion.mpr ⟨j,hj,hx⟩)
  let : DecidableEq L.Index := fun a b => Classical.propDecidable (a = b)
  rcases hv' with hs|hs
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hs⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hb,i,hs⟩)

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
