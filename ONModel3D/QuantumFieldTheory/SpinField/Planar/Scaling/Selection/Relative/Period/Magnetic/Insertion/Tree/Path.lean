module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Opening
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A path from a distinguished opening to the root is assembled from multiplications by siblings and applications of the remaining walls. It transports all three readings together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

variable [CommRing J] [Module J E] [Fintype κ]

def Path (J : Type) [CommRing J] [Module J E] (i : ι) (k : Bool)
    (F : Branch E ι → Branch E ι) : Prop :=
  ∀ f : Context E J, f.Linear → ∃ g : Context E J, g.Linear ∧
    (k = true → f.sibling = 0 → g.sibling = 0) ∧
    ∀ x, f.value (F x).base = g.value x.base ∧ f.read (F x) = g.read x ∧
      f.toReading.edge (F x) i = g.toReading.edge x i

namespace Path

variable {i : ι} {k : Bool} {F G : Branch E ι → Branch E ι}

theorem identity : Path J (E := E) i k id :=
  fun f h => ⟨f,h,fun _ => id,fun _ => ⟨rfl,rfl,rfl⟩⟩

theorem comp (h : Path J i k F) (h' : Path J i k G) : Path J i k (F ∘ G) := by
  intro f hf
  obtain ⟨g,hg,sg,vg⟩ := h f hf
  obtain ⟨l,hl,sl,vl⟩ := h' g hg
  refine ⟨l,hl,fun hk => sl hk ∘ sg hk,fun x => ?_⟩
  exact ⟨(vg (G x)).1.trans (vl x).1,(vg (G x)).2.1.trans (vl x).2.1,
    (vg (G x)).2.2.trans (vl x).2.2⟩

theorem wall (c : Template E J κ) (b : Bool) {j : ι} (h : i ≠ j) :
    Path J i k (c.wall.pass b j) := by
  intro f hf
  refine ⟨f.below c.wall b,hf.below c b,fun _ => f.below_zero c.wall b,fun x =>
    ⟨rfl,f.read_below c.wall x b j,?_⟩⟩
  rw [Reading.edge_pass,ite_eq_right h,add_zero]
  rfl

theorem side [IsScalarTower J E E] {y : Branch E ι} (hy : k = true → y.Outside)
    (h₁ : y.first i = 0) (h₂ : y.second i = 0) : Path J i k (· * y) := by
  intro f hf
  refine ⟨f.beside y,hf.beside y,fun hk hz => f.beside_zero y hz (hy hk),
    fun x => ⟨rfl,f.read_beside x y,?_⟩⟩
  rw [Reading.edge_mul]
  have hzero : (f.toReading.adjoining x.base).edge y i = 0 := by
    rw [Reading.edge,h₁,h₂,map_zero,map_zero,add_zero]
  rw [hzero,add_zero]
  rfl

theorem left [IsScalarTower J E E] {y : Branch E ι} (hy : k = true → y.Outside)
    (h₁ : y.first i = 0) (h₂ : y.second i = 0) : Path J i k (y * ·) := by
  rw [show (y * ·) = (· * y) from funext (mul_comm y)]
  exact side hy h₁ h₂

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
