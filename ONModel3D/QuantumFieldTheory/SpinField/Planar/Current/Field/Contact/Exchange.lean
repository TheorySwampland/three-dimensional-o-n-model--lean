module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Cost

/-! Switch the two marked segments at a site while keeping their
four labelled half-edges. The involution acts on a matching together
with its positions. It preserves all the allowed direction bits for a
pure insertion at the site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact

open StatisticalMechanics PhaseDiagram XY.Current.Label
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open scoped Classical

set_option synthInstance.maxSize 1024

namespace Local

def transpose (k : ℕ) (z : Tag k) : Tag k :=
  if h : k = 2 then
    (Fin.cast h.symm (finTwoEquiv.symm z.2),finTwoEquiv (Fin.cast h z.1))
  else z

theorem invol (k : ℕ) : Function.Involutive (transpose k) := by
  by_cases h : k = 2
  · subst k
    intro z
    simp [transpose]
  exact fun z => by simp [transpose,h]

theorem different (k : ℕ) (hk : k = 2) (i : Fin k) :
    (transpose k (i,false)).1 ≠ (transpose k (i,true)).1 := by
  subst k
  simp [transpose]

variable {H : Type} {k : ℕ} {p : Pairing H} (e : Position p k)

def port : Tag k ↪ H := ((invol k).toPerm _).toEmbedding.trans e.val

theorem port_at (j : Tag k) : port e j = e.val (transpose k j) := rfl

theorem port_old (j : Tag k) : port e (transpose k j) = e.val j :=
  congrArg e.val ((invol k) j)

theorem port_range : Set.range (port e) = Set.range e.val := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨transpose k j,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,port_old e j⟩

def joined (x : H) := if h : x ∈ Set.range (port e)
  then port e ((Pair.reverse k).val h.choose) else p.val x

theorem joined_port (j : Tag k) : joined e (port e j) = port e ((Pair.reverse k).val j) := by
  have h : port e j ∈ Set.range (port e) := ⟨j,rfl⟩
  rw [joined,dite_eq_left h,(port e).injective h.choose_spec]

theorem joined_else {x : H} (hx : x ∉ Set.range e.val) : joined e x = p.val x := by
  rw [joined,dite_eq_right (by rwa [port_range])]

theorem other {x : H} (hx : x ∉ Set.range e.val) : p.val x ∉ Set.range e.val := by
  rintro ⟨j,hj⟩
  apply hx
  refine ⟨(Pair.reverse k).val j,?_⟩
  rw [← e.property,hj,p.property.1]

def matching : Pairing H := by
  refine ⟨joined e,?_,?_⟩
  · intro x
    by_cases h : x ∈ Set.range (port e)
    · obtain ⟨j,rfl⟩ := h
      rw [joined_port,joined_port,(Pair.reverse k).property.1]
    rw [port_range] at h
    rw [joined_else e h,joined_else e (other e h),p.property.1]
  intro x
  by_cases h : x ∈ Set.range (port e)
  · obtain ⟨j,rfl⟩ := h
    rw [joined_port]
    exact (port e).injective.ne ((Pair.reverse k).property.2 j)
  rw [port_range] at h
  rw [joined_else e h]
  exact p.property.2 x

def changed : Position (matching e) k := ⟨port e,joined_port e⟩

theorem old_point (j : Tag k) :
    (changed e).val (transpose k j) = e.val j := port_old e j

theorem port_twice (j : Tag k) : port (changed e) j = e.val j := old_point e j

theorem twice : matching (changed e) = p := by
  refine Subtype.ext (funext fun x => ?_)
  change joined (changed e) x = p.val x
  by_cases h : x ∈ Set.range e.val
  · obtain ⟨j,rfl⟩ := h
    rw [e.property,← port_twice e j,joined_port,port_twice]
  have hc : x ∉ Set.range (changed e).val := by
    change x ∉ Set.range (port e)
    rwa [port_range]
  rw [joined_else _ hc]
  exact joined_else e h

theorem retained {a : H → Bool} {b : Bool}
    (h : respects a b p e) : respects a b (matching e) (changed e) := by
  refine ⟨fun j => h.1 (transpose k j),?_⟩
  intro x hx
  change x ∉ Set.range (port e) at hx
  rw [port_range] at hx
  change a (joined e x) = _
  rw [joined_else _ hx]
  exact h.2 _ hx

end Local

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ} {k : V → ℕ}

abbrev Marked (R : Rotor V E) (n : E ⊕ V → ℕ) (k : V → ℕ) :=
  Σ P : Stitch (At R n), Marks (At R n) P k

def exchange (t : Marked R n k) : Marked R n k :=
  ⟨fun x => Local.matching (t.2 x),fun x => Local.changed (t.2 x)⟩

theorem marked_ext {t u : Marked R n k} (hp : t.1 = u.1)
    (he : ∀ x j, (t.2 x).val j = (u.2 x).val j) : t = u := by
  obtain ⟨P,e⟩ := t
  obtain ⟨Q,f⟩ := u
  change P = Q at hp
  subst Q
  exact congrArg (Sigma.mk P) (funext fun x => Subtype.ext (Function.Embedding.ext (he x)))

theorem exchange_invol : Function.Involutive (exchange (R := R) (n := n) (k := k)) := by
  intro t
  exact marked_ext (funext fun x => Local.twice (t.2 x))
    (fun x => Local.port_twice (t.2 x))

theorem legal_exchange {a : Bits n} {b : V → Bool} (t : Marked R n k) :
    legal (At R n) k (pointing R a) b (exchange t).1 (exchange t).2 ↔
      legal (At R n) k (pointing R a) b t.1 t.2 := by
  have ht (u : Marked R n k)
      (h : legal (At R n) k (pointing R a) b u.1 u.2) :
      legal (At R n) k (pointing R a) b (exchange u).1 (exchange u).2 :=
    fun x => Local.retained _ (h x)
  refine ⟨fun h => ?_,ht t⟩
  have he := ht (exchange t) h
  rwa [exchange_invol t] at he

theorem retained {b : V → Bool} {t : Marked R n k} (s : (pin b t.2).Solution) :
    Nonempty (pin b (exchange t).2).Solution := by
  let a := (pinned b t.2).symm s
  exact ⟨pinned b (exchange t).2 ⟨a.val,(legal_exchange t).mpr a.property⟩⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem weighted_reward (b : V → Bool) (t : Marked R n k) :
    intensity t.1 * reward b t.2 = positions R n k b t.1 t.2 / denominator (At R n) k := by
  have h₁ := denominator_pos (At R n) 0
  have h₂ := denominator_pos (At R n) k
  have hp := dimension_pos t.1
  unfold intensity reward
  field_simp

theorem reward_exchange (b : V → Bool) (t : Marked R n k) :
    intensity (exchange t).1 * reward b (exchange t).2 = intensity t.1 * reward b t.2 := by
  rw [weighted_reward b (exchange t),weighted_reward b t]
  simp only [positions,legal_exchange]

theorem sum_exchange (b : V → Bool) (F : Marked R n k → ℝ) :
    (∑ t : Marked R n k, intensity t.1 * reward b t.2 * F (exchange t)) =
      ∑ t : Marked R n k, intensity t.1 * reward b t.2 * F t := by
  refine Fintype.sum_equiv (exchange_invol.toPerm _) _ _ (fun t => ?_)
  exact congrArg (· * F (exchange t)) (reward_exchange b t).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact
end
