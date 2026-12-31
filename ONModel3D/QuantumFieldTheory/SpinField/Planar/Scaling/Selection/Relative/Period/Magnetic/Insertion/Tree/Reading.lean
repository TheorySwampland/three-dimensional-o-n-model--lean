module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Wall
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A reading of a branch splits into the root insertion and the responses of individual seams. Moving the observation down a wall only changes which reading receives the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

variable [CommRing J]

structure Reading (E J : Type) [CommRing E] [CommRing J] where
  value : E →+ J
  variation : E →+ J

namespace Reading

variable (f : Reading E J) (w : Wall E) (x : Branch E ι)

def total := f.variation x.base + f.value x.total

def root := f.variation x.openPart + f.value x.closed

def edge (j : ι) := f.variation (x.first j) + f.value (x.second j)

theorem decomposition {s : Finset ι} (h : x.Complete s) :
    f.total x = f.root x + ∑ j ∈ s, f.edge x j := by
  rw [total,root,Branch.openPart,map_sub]
  simp only [edge,sum_add_distrib,← map_sum,← h.1,← h.2,map_sub]
  abel

def pull (k : Bool) : Reading E J where
  value := f.value.comp w.erase
  variation := if k then f.variation + f.value.comp w.inside else f.variation.comp w.erase

theorem root_pass (k : Bool) (i : ι) :
    f.root (w.pass k i x) = (f.pull w k).root x := by
  cases k
  · simp only [root,Branch.openPart,pull,Wall.pass,Wall.across,Wall.first,
      Bool.false_eq_true,ite_false,add_zero,AddMonoidHom.comp_apply,map_sub]
  rw [root,w.open_inside,w.closed_inside]
  simp only [root,pull,ite_true,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,map_add]
  abel

theorem edge_pass (k : Bool) (i j : ι) :
    f.edge (w.pass k i x) j = (f.pull w k).edge x j +
      if j = i then f.variation (w.first k x.base) + f.value (w.second k x.base) else 0 := by
  by_cases h : j = i <;> cases k <;>
    simp [edge,Wall.pass,Wall.across,Wall.carry,pull,h] <;> abel

def adjoining (a : E) : Reading E J :=
  let m : E →+ E := ⟨⟨(· * a),zero_mul a⟩,fun x y => add_mul x y a⟩
  ⟨f.value.comp m,f.variation.comp m⟩

theorem edge_mul (y : Branch E ι) (j : ι) :
    f.edge (x*y) j = (f.adjoining y.base).edge x j + (f.adjoining x.base).edge y j := by
  change f.variation (x.first j*y.base+x.base*y.first j) +
    f.value (x.second j*y.base+x.base*y.second j) =
    f.variation (x.first j*y.base)+f.value (x.second j*y.base)+
      (f.variation (y.first j*x.base)+f.value (y.second j*x.base))
  rw [mul_comm x.base (y.first j),mul_comm x.base (y.second j),map_add,map_add]
  abel

theorem root_mul {y : Branch E ι} (h : y.Outside) :
    f.root (x*y) = (f.adjoining y.base).root x := by
  change f.variation (x.base*y.base-(x.missing*y.base+x.base*y.missing)) +
    f.value (x.closed*y.base+x.base*y.closed) =
    f.variation ((x.base-x.missing)*y.base)+f.value (x.closed*y.base)
  simp only [h.1,h.2,mul_zero,add_zero,sub_mul]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
