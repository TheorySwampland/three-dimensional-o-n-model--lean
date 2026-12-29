module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region

/-! Two disjoint holes have a unique intermediate pattern whenever the
initial and final records agree on the complement of the union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Assembly

open UniqueCFT.Entropy Finset
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)

variable {α : Type} [DecidableEq α] {D s t : Finset α} {p q r : Pattern D}

def divide (h : s ⊆ D) : Pattern D ≃ Pattern (D \ s) × Pattern s :=
  split disjoint_sdiff_self_left (sdiff_union_of_subset h)

theorem divide_apply (h : s ⊆ D) (p : Pattern D) :
    divide h p = (rest s p,restrictBits h p) := rfl

theorem divide_rest (h : s ⊆ D) (x : Pattern (D \ s)) (y : Pattern s) :
    rest s ((divide h).symm (x,y)) = x :=
  congrArg Prod.fst ((divide h).apply_symm_apply (x,y))

theorem divide_hole (h : s ⊆ D) (x : Pattern (D \ s)) (y : Pattern s) :
    restrictBits h ((divide h).symm (x,y)) = y :=
  congrArg Prod.snd ((divide h).apply_symm_apply (x,y))

def splice (s : Finset α) (p q : Pattern D) : Pattern D :=
  fun i => if i.val ∈ s then q i else p i

theorem agree : rest s p = rest s q ↔ ∀ i : ↥D, i.val ∉ s → p i = q i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i.val,mem_sdiff.mpr ⟨i.prop,hi⟩⟩
  · intro h
    funext i
    exact h ⟨i.val,(mem_sdiff.mp i.prop).1⟩ (mem_sdiff.mp i.prop).2

theorem restrict_eq (hs : t ⊆ D) (hd : Disjoint s t) (h : rest s p = rest s q) :
    restrictBits hs p = restrictBits hs q :=
  funext fun i => agree.mp h ⟨i.val,hs i.prop⟩ (disjoint_right.mp hd i.prop)

theorem initial (s : Finset α) (p q : Pattern D) : rest s p = rest s (splice s p q) :=
  agree.mpr fun i hi => by simp [splice,hi]

theorem finish (h : rest (s ∪ t) p = rest (s ∪ t) q) :
    rest t (splice s p q) = rest t q := by
  apply agree.mpr
  intro i hi
  by_cases hs : i.val ∈ s
  · simp [splice,hs]
  exact (ite_eq_right hs).trans (agree.mp h i fun he => (mem_union.mp he).elim hs hi)

theorem joined (h₁ : rest s p = rest s r) (h₂ : rest t r = rest t q) :
    rest (s ∪ t) p = rest (s ∪ t) q := by
  apply agree.mpr
  intro i hi
  exact (agree.mp h₁ i (fun h => hi (mem_union_left _ h))).trans
    (agree.mp h₂ i (fun h => hi (mem_union_right _ h)))

theorem unique (hd : Disjoint s t) (h₁ : rest s p = rest s r) (h₂ : rest t r = rest t q) :
    r = splice s p q := by
  funext i
  by_cases hi : i.val ∈ s
  · exact (agree.mp h₂ i (disjoint_left.mp hd hi)).trans (ite_eq_left hi).symm
  exact (agree.mp h₁ i hi).symm.trans (ite_eq_right hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Assembly
end
