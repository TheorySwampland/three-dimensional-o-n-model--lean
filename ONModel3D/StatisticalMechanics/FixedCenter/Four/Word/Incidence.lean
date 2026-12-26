module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Primary
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Family
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Definition

/-! Incidence bounds for the words on the endpoints of physical edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}
open Finset

theorem same_refl (G : Graph N V E) (p : Bool) (i : Side E) : same G p i i := by
  unfold same
  split <;> rfl

theorem same_comm (G : Graph N V E) (p : Bool) (i j : Side E) :
    same G p i j ↔ same G p j i := by
  unfold same
  split <;> exact eq_comm

theorem primary_eq {p : Bool} {i j : Side E} (h : same G p i j) :
    primary G p i = primary G p j := by
  cases p <;> simp only [same, primary, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;>
    rw [h]

variable [Fintype E] [DecidableEq V]

def incident (G : Graph N V E) (x : V) := univ.filter fun e => G.u e = x ∨ G.v e = x

def at_site (G : Graph N V E) (x : V) := univ.filter fun i : Side E => corner G.u G.v i = x

theorem mem_incident (G : Graph N V E) (i : Side E) :
    i.1 ∈ incident G (corner G.u G.v i) := by
  rw [incident, mem_filter]
  exact ⟨mem_univ _, by unfold corner; split <;> simp⟩

theorem at_site_card (hd : Fill.Degree G) (x : V) : (at_site G x).card ≤ 12 := by
  have hs : at_site G x ⊆ incident G x ×ˢ (univ : Finset Bool) := by
    intro i hi
    rw [mem_product]
    rw [at_site, mem_filter] at hi
    exact ⟨hi.2 ▸ mem_incident G i, mem_univ _⟩
  refine (card_le_card hs).trans ?_
  rw [card_product, card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_right 2 (hd x)

variable [DecidableEq E]

theorem incident_count (hd : Fill.Degree G) (e : E) :
    (univ.filter fun i : Side E => e ∈ incident G (corner G.u G.v i)).card ≤ 24 := by
  have hs : (univ.filter fun i : Side E => e ∈ incident G (corner G.u G.v i)) ⊆
      at_site G (G.u e) ∪ at_site G (G.v e) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, incident] at hi
    simpa only [mem_union, at_site, mem_filter, mem_univ, true_and, eq_comm] using hi
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (at_site_card hd _) (at_site_card hd _)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
