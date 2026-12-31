module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Branch
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A marked wall transports earlier defects and creates precisely one new defect. The insertion point chooses the side with the undifferentiated template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

/-- The three maps are the erased state, the same contraction with its
reading differentiated, and the contraction with the inverse differentiated.
The last two include the sign from subtracting the contraction. -/
structure Wall (E : Type) [CommRing E] where
  erase : E →+ E
  inside : E →+ E
  inverse : E →+ E

namespace Wall

variable (w : Wall E)

def first (k : Bool) (x : E) := if k then w.erase x - x else 0

def second (k : Bool) (x : E) := w.inverse x + if k then 0 else w.inside x

def across (k : Bool) (x : E) := if k then x else w.erase x

def carry (k : Bool) (x y : E) := w.erase y + if k then w.inside x else 0

def pass (k : Bool) (i : ι) (x : Branch E ι) : Branch E ι where
  base := w.erase x.base
  total := w.erase x.total + w.inside x.base + w.inverse x.base
  missing := w.across k x.missing + w.first k x.base
  closed := w.erase x.closed + if k then w.inside x.openPart else 0
  first j := w.across k (x.first j) + if j = i then w.first k x.base else 0
  second j := w.carry k (x.first j) (x.second j) + if j = i then w.second k x.base else 0

theorem open_inside (i : ι) (x : Branch E ι) :
    (w.pass true i x).openPart = x.openPart := by
  simp only [Branch.openPart,pass,across,first,ite_true]
  abel

theorem closed_inside (i : ι) (x : Branch E ι) :
    (w.pass true i x).closed = w.erase x.closed + w.inside x.openPart := by
  simp only [pass,ite_true]

theorem outside (i : ι) {x : Branch E ι} (h : x.Outside) :
    (w.pass false i x).Outside := by
  simp [Branch.Outside,pass,first,across,h.1,h.2]

theorem complete {s : Finset ι} {i : ι} (hi : i ∈ s) {x : Branch E ι}
    (hx : x.Complete s) (k : Bool) : (w.pass k i x).Complete s := by
  have hsum (t : E) : ∑ j ∈ s, (if j = i then t else 0) = t := by
    rw [sum_ite_eq' _ _ _,ite_eq_left hi]
  have h₁ := hx.1
  have h₂ := hx.2
  cases k <;> constructor <;>
    simp only [pass,across,carry,first,second,Branch.openPart,ite_true,Bool.false_eq_true,
      ite_false,map_sub,Finset.sum_add_distrib,hsum,← map_sum,← h₁,← h₂,sum_const_zero] <;> abel

theorem fresh (k : Bool) {i : ι} {x : Branch E ι} (h : x.first i = 0) (g : x.second i = 0) :
    (w.pass k i x).first i = w.first k x.base ∧
    (w.pass k i x).second i = w.second k x.base := by
  cases k <;> simp [pass,h,g,carry,across]

theorem prior (k : Bool) {i j : ι} (h : j ≠ i) (x : Branch E ι) :
    (w.pass k i x).first j = w.across k (x.first j) ∧
    (w.pass k i x).second j = w.carry k (x.first j) (x.second j) := by
  simp [pass,h]

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
