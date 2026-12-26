module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Axial

/-! Each exceptional label can obstruct at most one isolated label per reflected projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position

open Finset

open Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {ρ u : ℕ} {c : Fin 3}

def lonely (D : Finset (Tag f n)) (ξ : Tag f n → Site) (c : Fin 3) (u : ℕ) :=
  D.filter fun a => ∀ j ∈ D, j ≠ a → 12*(u:ℤ) ≤ |ξ a c - ξ j c|

def hidden (D : Finset (Tag f n)) (ξ : Tag f n → Site) (c : Fin 3) (u : ℕ)
    (p : Endpoint f n) :=
  (lonely D ξ c u).filter fun a => |ξ a c - project ξ c p.1 p.2| < 4*(u:ℤ)

def remove (A : Layout B f) (D : Finset (Tag f n)) (ξ : Tag f n → Site) (c : Fin 3) (u : ℕ) :=
  D ∩ A.except n ∪ (Box.ends (D ∩ A.except n)).biUnion (hidden D ξ c u)

def kept (A : Layout B f) (D : Finset (Tag f n)) (ξ : Tag f n → Site) (c : Fin 3) (u : ℕ) :=
  lonely D ξ c u \ remove A D ξ c u

theorem hidden_card (p : Endpoint f n) : #(hidden D ξ c u p) ≤ 1 := by
  refine card_le_one.2 ?_
  intro a ha j hj
  obtain ⟨ha,h₁⟩ := mem_filter.1 ha
  obtain ⟨hj,h₂⟩ := mem_filter.1 hj
  by_contra he
  have hh := (mem_filter.1 ha).2 j (mem_filter.1 hj).1 (Ne.symm he)
  have := abs_lt.1 h₁
  have := abs_lt.1 h₂
  rw [abs_eq_max_neg] at hh
  omega

theorem remove_card : #(remove A D ξ c u) ≤ 3 * #(D ∩ A.except n) := by
  refine (card_union_le _ _).trans (add_le_add_right
    (card_biUnion_le.trans (sum_le_card_nsmul _ _ 1 fun p _ => hidden_card p)) _ |>.trans ?_)
  rw [Box.card_ends, smul_eq_mul,mul_one]
  omega

theorem kept_card : #(lonely D ξ c u) ≤ #(kept A D ξ c u) + 3 * #(D ∩ A.except n) := by
  have he := le_card_sdiff (t := lonely D ξ c u) (s := remove A D ξ c u)
  have := remove_card (A := A) (D := D) (ξ := ξ) (c := c) (u := u)
  unfold kept
  omega

theorem kept_vacant {a : Tag f n} (ha : a ∈ kept A D ξ c u) :
    Vacant A D ξ c u a := by
  obtain ⟨ha,he⟩ := mem_sdiff.1 ha
  obtain ⟨hd,h₁⟩ := mem_filter.1 ha
  refine ⟨hd,fun ho => he (mem_union_left _ (mem_inter.2 ⟨hd,ho⟩)),?_,?_⟩
  · intro j hj hne
    exact (show 4*(u:ℤ) ≤ 12*u by omega).trans (h₁ j hj hne)
  · intro j hj t
    by_contra! hh
    exact he (mem_union_right _ (mem_biUnion.2 ⟨(j,t),mem_over.2 hj,mem_filter.2 ⟨ha,hh⟩⟩))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position
end
