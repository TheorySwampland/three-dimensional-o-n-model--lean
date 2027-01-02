module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Parcel
import Mathlib.Tactic.Linarith

/-! A gap between active annuli separates the corresponding mesh tasks, including tasks from unrelated levels. In particular their finite images are disjoint. -/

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

def Gaps (P : I → Space) (A : I → ℝ) :=
  ∀ ⦃i j : I⦄, i ≠ j → ∀ ⦃x y : Space⦄, A i ≤ dist (P i) x → dist (P i) x ≤ 5*A i →
    A j ≤ dist (P j) y → dist (P j) y ≤ 5*A j → (A i+A j)/2 < dist x y

namespace Parcel

variable (hp : Gaps P A) (h : ∀ i ∈ S₀, u.Parcel G r m₀ (P i) (A i) D (J i))

include hp h

theorem cross {i j : I} (hi : i ∈ S₀) (hj : j ∈ S₀) (hne : i ≠ j)
    {x y : Query L n ℓ M w R z} (hx : x ∈ J i) (hy : y ∈ J j) :
    (G.mesh r).apart x y := by
  apply (u.apart_iff G r x y).mpr
  have he := hp hne ((h i hi).inner _ hx) ((h i hi).outer _ hx)
    ((h j hj).inner _ hy) ((h j hj).outer _ hy)
  unfold separated
  have hpos (x : Query L n ℓ M w R z) :
      0 ≤ (R:ℝ) * u.side (L.level (source x.val)) :=
    mul_nonneg (Nat.cast_nonneg _) (u.positive _).le
  linarith only [he,(h i hi).small _ hx,(h j hj).small _ hy,hpos x,hpos y]

theorem disjoint : (S₀ : Set I).PairwiseDisjoint J := by
  intro i hi j hj hne
  exact Finset.disjoint_left.mpr fun x hx hy =>
    (G.mesh r).no_self x (cross hp h hi hj hne hx hy)

theorem pairwise : ((S₀.biUnion J : Finset _) : Set _).Pairwise (G.mesh r).apart := by
  intro x hx y hy hne
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  by_cases hh : i = j
  · subst j
    exact (h i hi).apart hx hy hne
  exact cross hp h hi hj hh hx hy

end Parcel

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
