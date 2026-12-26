module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Character

/-! For one observation the leaf angle is the central angle multiplied
by the sole increment. Each bond then has its single-time charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

def single (E : Type) : Bond E 1 ≃ Leaf.Bond E where
  toFun a := Sum.elim Leaf.k (fun b => Leaf.c b.1) a
  invFun a := if a.2 then .inl a.1 else .inr (a.1,0)
  left_inv a := by
    rcases a with i | ⟨i,j⟩
    · rfl
    · rw [Subsingleton.elim j 0]
      rfl
  right_inv a := by
    rcases a with ⟨i,_ | _⟩ <;> rfl

def relabel (E : Type) : Flow (Bond E 1) ≃ Flow (Leaf.Bond E) where
  toFun n a := n ((single E).symm a.1,a.2)
  invFun n a := n (single E a.1,a.2)
  left_inv n := by funext a; simp
  right_inv n := by funext a; simp

theorem relabel_apply (n : Flow (Bond E 1)) (a : Bond E 1) (b : Bool) :
    relabel E n (single E a,b) = n (a,b) := by simp [relabel]

theorem net_relabel (n : Flow (Bond E 1)) (a : Bond E 1) :
    Arrow.net (relabel E n) (single E a) = Arrow.net n a := by
  simp only [Arrow.net, relabel_apply]

def leafAngle (x : Vertex V E 1 → Circle) : Leaf.Vertex V E → Circle
  | .inl i => x (.inl (.inl i))
  | .inr (.inl e) => x (.inl (.inr e))
  | .inr (.inr i) => x (.inl (.inr i.1)) * x (.inr (i,0))

def angleDiff (y : Leaf.Vertex V E → Circle) : Vertex V E 1 → Circle
  | .inl (.inl i) => y (.inl i)
  | .inl (.inr e) => y (.inr (.inl e))
  | .inr (i,_) => y (.inr (.inr i)) / y (.inr (.inl i.1))

theorem leafAngle_diff (y : Leaf.Vertex V E → Circle) : leafAngle (angleDiff y) = y := by
  funext a
  rcases a with i | e | i <;> simp [leafAngle, angleDiff]

theorem single_apply (u v : E → V) (a : Bond E 1) (x : Vertex V E 1 → Circle) :
    χ u v a x = leafAngle x (Leaf.src u v (single E a)) /
      leafAngle x (Leaf.dst V (single E a)) := by
  rcases a with i | ⟨i,j⟩
  · rw [terminal_apply, ← div_mul_eq_div_div]
    simp [single, Leaf.k, Leaf.src, Leaf.dst, src, dst, leafAngle]
  · rw [step_apply, Subsingleton.elim j 0]
    simp [single, Leaf.c, Leaf.src, Leaf.dst, leafAngle]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
