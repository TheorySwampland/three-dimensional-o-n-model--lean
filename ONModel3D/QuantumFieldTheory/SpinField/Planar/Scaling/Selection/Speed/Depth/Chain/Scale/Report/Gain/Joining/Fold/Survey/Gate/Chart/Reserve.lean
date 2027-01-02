module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Record

/-! Record all spins and entire private subtrees contained in a spatial set. The condition on every descendant ensures closure under the actual board updates. -/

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

open Shield.Layer (Below)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)

variable {h e l : ℕ} {a₀ b₀ : Site} {T : Finset Site}

open Shield.Layer (Scope)
open Shield.Layer.Sensor (board pins children)
open Shield.Raw (Evidence)
open Shield.Raw.Gate (Recorded ringLetters letters_eq)

variable {B U : Type} {b₁ : U → B} {S : Set Space}

namespace MeshScale

def contained (u : MeshScale m) (ℓ : ℕ) (σ : Sensor L) (S : Set Space) (x : L.Index) :=
  ∀ j, Below L x j → u.center L j ∈ S ∧ ∀ p ∈ pins σ j, u.site ℓ p ∈ S

def reserve (u : MeshScale m) (ℓ : ℕ) (σ : Sensor L) (b₁ : U → B) (S : Set Space) :
    Scope (board σ b₁) where
  cells := univ.filter (u.contained ℓ σ S)
  spins := L.region.filter (fun p => u.site ℓ p ∈ S)
  branch := by
    rintro (p|x) hx j h
    · exact (notMem_empty _ h).elim
    obtain ⟨d,_,rfl⟩ := mem_image.mp (show j ∈ children L (.inr x) from h)
    exact mem_filter.mpr ⟨mem_univ _,fun k hk =>
      (mem_filter.mp hx).2 k ((Below.daughter _ _).trans hk)⟩
  raw := fun _ hx j h => mem_filter.mpr
    ⟨j.property,((mem_filter.mp hx).2 _ (.self _ _)).2 _ h⟩

theorem cell_mem : x ∈ (u.reserve ℓ σ b₁ S).cells ↔ u.contained ℓ σ S x :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem spins_mem : p ∈ (u.reserve ℓ σ b₁ S).spins ↔ p ∈ L.region ∧ u.site ℓ p ∈ S :=
  mem_filter

theorem outside {T : Finset Site} {A : Finset L.Index}
    (hs : ∀ p ∈ T, u.site ℓ p ∉ S) (ha : ∀ x ∈ A, u.center L x ∉ S) :
    (u.reserve ℓ σ b₁ S).Outside T A :=
  ⟨disjoint_left.mpr fun _ hp h => hs _ h (spins_mem.mp hp).2,
    disjoint_left.mpr fun _ hx h => ha _ h ((cell_mem.mp hx) _ (.self _ _)).1⟩

theorem letters_add [Nonempty U] (u : MeshScale m) (σ : Sensor L) (b₁ : U → B)
    (hT : ∀ p ∈ T, ∀ hp : (h,p) ∈ L.nodes, u.contained ℓ σ S (.inr ⟨(h,p),hp⟩)) :
    (Evidence.record (ringLetters L b₁ h T)).Adds (u.reserve ℓ σ b₁ S).read := by
  refine ⟨empty_subset _,fun x y he => letters_eq.mpr ?_⟩
  intro p hp
  by_cases hh : (h,p) ∈ L.nodes
  · rw [L.atom_eq x hh,L.atom_eq y hh]
    exact congrArg b₁ (he _ (cell_mem.mpr (hT p hp hh))).symm
  simp only [Layout.atom,dite_eq_right hh]

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
