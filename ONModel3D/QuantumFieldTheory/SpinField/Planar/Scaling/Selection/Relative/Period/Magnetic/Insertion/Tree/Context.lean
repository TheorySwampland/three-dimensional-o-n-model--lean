module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Reading
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! As the observation descends the path from the exterior, a sibling forest can own the insertion. Its contribution then acts on the ordinary state only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

variable [CommRing J]

structure Context (E J : Type) [CommRing E] [CommRing J] extends Reading E J where
  sibling : E →+ J

namespace Context

variable (f : Context E J) (w : Wall E) (x y : Branch E ι)

def read := f.toReading.root x + f.sibling x.base

def start (V : Reading E J) : Context E J := ⟨V,0⟩

theorem read_start (V : Reading E J) : (start V).read x = V.root x := by
  simp [start,read]

def below (k : Bool) : Context E J :=
  ⟨f.toReading.pull w k,f.sibling.comp w.erase⟩

theorem read_below (k : Bool) (i : ι) : f.read (w.pass k i x) = (f.below w k).read x := by
  rw [read,Reading.root_pass]
  rfl

def times (a : E) : E →+ E where
  toFun x := x*a
  map_zero' := zero_mul _
  map_add' _ _ := add_mul ..

def beside : Context E J :=
  ⟨f.toReading.adjoining y.base,
    f.sibling.comp (times y.base) - f.variation.comp (times y.missing) +
      f.value.comp (times y.closed)⟩

theorem read_beside : f.read (x*y) = (f.beside y).read x := by
  change f.variation (x.base*y.base-(x.missing*y.base+x.base*y.missing)) +
    f.value (x.closed*y.base+x.base*y.closed) + f.sibling (x.base*y.base) =
    f.variation ((x.base-x.missing)*y.base)+f.value (x.closed*y.base) +
      (f.sibling (x.base*y.base)-f.variation (x.base*y.missing)+f.value (x.base*y.closed))
  rw [sub_mul,map_sub,map_add,map_add,map_sub]
  abel

theorem below_zero (k : Bool) (h : f.sibling = 0) : (f.below w k).sibling = 0 := by
  simp [below,h]

theorem beside_zero (h : f.sibling = 0) (hy : y.Outside) : (f.beside y).sibling = 0 := by
  ext x
  change f.sibling (x*y.base)-f.variation (x*y.missing)+f.value (x*y.closed) = 0
  simp only [hy.1,hy.2,h,mul_zero,map_zero,AddMonoidHom.zero_apply,sub_self,add_zero]

theorem read_outside (hx : x.Outside) :
    f.read x = (f.variation + f.sibling) x.base := by
  simp [read,Reading.root,Branch.openPart,hx.1,hx.2]

theorem read_zero (h : f.sibling = 0) (hx : x.Outside) : f.read x = f.variation x.base := by
  rw [read_outside f x hx,h,add_zero]

end Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
