module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceSwap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceCycle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkTail
public import Mathlib.Algebra.BigOperators.Pi

/-! A marked departure carries the past of the first orbit. At every
intermediate stage its past misses both the mark and the departure
on the second orbit. The graph path may therefore pass through sites
already visited by either orbit without changing any other old link. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Splice

variable {ω ν : Network} {p q x : Address}

theorem next_ne (h : InfiniteOrbit ω p) (n : ℕ) :
    (successor ω)^[n+1] p ≠ p := by
  intro he
  have he' : (stepPerm ω ^ ((n+1 : ℕ) : ℤ)) p = (stepPerm ω ^ (0 : ℤ)) p := by
    rw [zpow_natCast,zpow_zero]
    exact he
  have := h.2 he'
  omega

theorem prev_ne (h : InfiniteOrbit ω p) (n : ℕ) :
    (predecessor ω)^[n+1] p ≠ p := by
  intro he
  have he' : (stepPerm ω ^ (-((n+1 : ℕ) : ℤ))) p = (stepPerm ω ^ (0 : ℤ)) p := by
    rw [zpow_neg,zpow_natCast,← inv_pow,zpow_zero]
    exact he
  have := h.2 he'
  omega

/-- The mark is either the initial departure or a newly numbered one.
All pre-existing departures other than the initial one keep the same
predecessor. The offset counts the inserted outward steps. -/
structure Route (ω : Network) (p q : Address) (ν : Network) (x : Address) : Prop
    extends Extension ω ν where
  at_mark : IsAt ν false x
  original : ∀ z, IsAt ω false z → z ≠ p → z ≠ x
  unchanged : ∀ z, IsAt ω false z → z ≠ p → predecessor ν z = predecessor ω z
  past : ∃ d : ℕ, ∀ n : ℕ, (predecessor ν)^[n+d+1] x = (predecessor ω)^[n+1] p
  avoids : ∀ n : ℕ, (predecessor ν)^[n+1] x ≠ x ∧ (predecessor ν)^[n+1] x ≠ q

theorem Route.start (h : Admissible ω) (hp : InfiniteOrbit ω p)
    (hn : ¬SameOrbit ω p q) : Route ω p q ω p := by
  refine ⟨Extension.refl h,hp.1,fun _ _ hne => hne,fun _ _ _ => rfl,⟨0,fun _ => rfl⟩,?_⟩
  intro n
  refine ⟨prev_ne hp n,?_⟩
  intro he
  apply hn
  rw [← he]
  exact sameOrbit_iterate_prev h.1 hp.1 _

theorem Route.occupied_prev (h : Route ω p q ν x) (n : ℕ) :
    IsAt ν false ((predecessor ν)^[n] x) :=
  (sameOrbit_iterate_prev h.change.1.1 h.at_mark n).2.1

theorem walk_sites (P : Site → Prop) (a b : Site) (ha : P a)
    (hs : ∀ x i, P x → P (x + displacement i)) : P b := by
  have axis (x : Site) (i : Fin 3) (hx : P x) (z : ℤ) : P (x + Pi.single i z) := by
    induction z using Int.induction_on with
    | zero => simpa using hx
    | succ n ih =>
      rw [Pi.single_add,← add_assoc]
      exact hs _ (i,true) ih
    | pred n ih =>
      rw [Pi.single_sub,sub_eq_add_neg,← add_assoc]
      exact hs _ (i,false) ih
  have h (S : Finset (Fin 3)) : P (a + ∑ i ∈ S, Pi.single i ((b-a) i)) := by
    induction S using Finset.induction_on with
    | empty => simpa using ha
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,add_comm (Pi.single _ _),← add_assoc]
      exact axis _ i ih _
  have ht := h Finset.univ
  rw [Finset.univ_sum_single,add_sub_cancel] at ht
  exact ht

end Splice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
