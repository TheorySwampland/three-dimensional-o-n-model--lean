module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Occupy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Split
import Mathlib.Tactic.Linarith

/-! Keep the common coordinates of a transported local choice together with the number of cells already paid for inside that window. -/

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

def overhead (u : MeshScale m) (M R : ℕ) (X : Space) (a : ℝ) (x : L.Index) :=
  u.side (L.level x) ≤ (2*R)*u.side M ∧
    dist (u.center L x) X ≤ 4*u.side (L.level x) ∧
    4*a ≤ u.side (L.level x)

structure Parcel (u : MeshScale m) (G : Scene L ℓ M w R z σ)
    (r : Issue L n → Prop) (m₀ : ℕ) (X : Space) (a D : ℝ)
    (V : Finset (Query L n ℓ M w R z)) : Prop where
  size : D ≤ V.card
  distance : ∀ i ∈ V, dist z ((G.mesh r).center i) ≤ 2
  side : ∀ i ∈ V, (G.mesh r).side i ≤ 1/4
  apart : (V : Set _).Pairwise (G.mesh r).apart
  small : ∀ i ∈ V, (100:ℝ)*R*u.side (L.level (source i.val)) ≤ a
  inner : ∀ i ∈ V, a ≤ dist X (u.center L (source i.val))
  outer : ∀ i ∈ V, dist X (u.center L (source i.val)) ≤ 5*a
  paid : ∃ A : Finset L.Index, A.card ≤ Scene.dueAt n R m₀ * V.card ∧
    ∀ x ∈ G.bookAt r m₀ (2*R) V, x ∈ A ∨ u.overhead M R X a x

theorem Inclusion.parcel (h : u.Inclusion g G n) (r : Issue L n → Prop)
    (m₀ : ℕ) {I : Finset (Query L n ℓ N v R o)}
    (hs : 60 * (span R (ranks n R) m₀ * u.side N) ≤ a₀)
    (hv : 4*a₀ ≤ v*u.side N) (hr : (100:ℝ)*R*u.side N ≤ a₀)
    (hc : ∀ s ∈ I, dist X (u.center L (source s.val)) ≤ 5*a₀)
    (hl : ∀ s ∈ I, a₀ ≤ dist X (u.center L (source s.val)))
    (ha : (I : Set _).Pairwise (g.mesh r).apart)
    (hb : (g.bookAt r m₀ v I).card ≤ Scene.dueAt n R m₀ * I.card)
    (hd : D ≤ I.card) : u.Parcel G r m₀ X a₀ D (I.map h.send) := by
  refine ⟨by rwa [card_map],?_,?_,h.pairwise r ha,?_,?_,?_,
    g.bookAt r m₀ v I,by rwa [card_map],?_⟩
  · intro i hi
    obtain ⟨s,_,rfl⟩ := mem_map.mp hi
    exact h.distance r s
  · intro i hi
    obtain ⟨s,_,rfl⟩ := mem_map.mp hi
    exact h.side r s
  · intro i hi
    obtain ⟨s,_,rfl⟩ := mem_map.mp hi
    exact (mul_le_mul_of_nonneg_left (u.size_le g s)
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))).trans hr
  · intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hi
    exact hl s hs
  · intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hi
    exact hc s hs
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  obtain ⟨s,hs',rfl⟩ := mem_map.mp hj
  exact (Scene.split_entry u g G r m₀ hs hv (hc s hs') rfl hx).imp_left
    fun he => mem_biUnion.mpr ⟨s,hs',he⟩

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
