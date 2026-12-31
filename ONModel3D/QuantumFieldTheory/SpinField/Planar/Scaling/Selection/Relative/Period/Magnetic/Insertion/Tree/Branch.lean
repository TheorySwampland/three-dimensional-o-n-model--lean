module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The state of an open marked forest at one fixed insertion point. The two components of the defect at a seam distinguish the moved exterior and the moved interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

@[ext]
structure Branch (E ι : Type) where
  base : E
  total : E
  missing : E
  closed : E
  first : ι → E
  second : ι → E

namespace Branch

def leaf (s : E) : Branch E ι := ⟨s,0,0,0,fun _ => 0,fun _ => 0⟩

instance : One (Branch E ι) := ⟨leaf 1⟩

instance : Mul (Branch E ι) where
  mul x y := ⟨x.base*y.base,x.total*y.base+x.base*y.total,
    x.missing*y.base+x.base*y.missing,x.closed*y.base+x.base*y.closed,
    fun i => x.first i*y.base+x.base*y.first i,fun i => x.second i*y.base+x.base*y.second i⟩

private theorem one_def : (1 : Branch E ι) = leaf 1 := rfl

private theorem mul_def (x y : Branch E ι) : x*y = ⟨x.base*y.base,x.total*y.base+x.base*y.total,
    x.missing*y.base+x.base*y.missing,x.closed*y.base+x.base*y.closed,
    fun i => x.first i*y.base+x.base*y.first i,fun i => x.second i*y.base+x.base*y.second i⟩ := rfl

instance : CommMonoid (Branch E ι) where
  mul_assoc x y z := by ext <;> simp only [mul_def] <;> ring
  one_mul x := by ext <;> simp [one_def,leaf,mul_def]
  mul_one x := by ext <;> simp [one_def,leaf,mul_def]
  mul_comm x y := by ext <;> simp only [mul_def] <;> ring

variable {x y : Branch E ι}

def openPart (x : Branch E ι) := x.base - x.missing

def Outside (x : Branch E ι) : Prop := x.missing = 0 ∧ x.closed = 0

def Complete (x : Branch E ι) (s : Finset ι) : Prop :=
  x.missing = ∑ i ∈ s, x.first i ∧ x.total - x.closed = ∑ i ∈ s, x.second i

theorem leaf_outside (s : E) : Outside (leaf (ι := ι) s) := ⟨rfl,rfl⟩

theorem leaf_complete (v : E) (s : Finset ι) : Complete (leaf v) s := by
  simp [Complete,leaf]

theorem Outside.mul (hx : x.Outside) (hy : y.Outside) : (x*y).Outside := by
  change x.missing*y.base+x.base*y.missing = 0 ∧ x.closed*y.base+x.base*y.closed = 0
  simp [hx.1,hx.2,hy.1,hy.2]

theorem Complete.mul {s : Finset ι} (hx : x.Complete s) (hy : y.Complete s) :
    (x*y).Complete s := by
  constructor
  · change x.missing*y.base+x.base*y.missing =
      ∑ i ∈ s, (x.first i*y.base+x.base*y.first i)
    rw [sum_add_distrib,← sum_mul,← mul_sum,hx.1,hy.1]
  change x.total*y.base+x.base*y.total-(x.closed*y.base+x.base*y.closed) =
    ∑ i ∈ s, (x.second i*y.base+x.base*y.second i)
  rw [sum_add_distrib,← sum_mul,← mul_sum,← hx.2,← hy.2]
  ring

theorem prod_complete {s : Finset ι} {t : Finset κ} {f : κ → Branch E ι}
    (h : ∀ j ∈ t, (f j).Complete s) : (∏ j ∈ t, f j).Complete s := by
  induction t using Finset.induction_on with
  | empty => rw [prod_empty]; exact leaf_complete 1 s
  | @insert i t hi ih =>
    rw [prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Branch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
