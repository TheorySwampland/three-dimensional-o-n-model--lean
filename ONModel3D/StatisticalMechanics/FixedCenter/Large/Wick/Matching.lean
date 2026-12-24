module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Matching polynomials with vertex and edge weights, dimer-hit/color-wick.md,
lines 179–194. They are the Gaussian moments of products of distinct linear
forms. A vertex is resolved either by its own weight or by an edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

variable {ι : Type*} [DecidableEq ι] {K : Type*} [CommRing K]

/-- The sum over all matchings of `S`, resolved at some vertex. -/
def matching (b : ι → K) (Q : ι → ι → K) (S : Finset ι) : K :=
  if h : S.Nonempty then
    b (h.choose) * matching b Q (S.erase (h.choose)) +
      ∑ t ∈ (S.erase (h.choose)).attach,
        Q (h.choose) t * matching b Q ((S.erase (h.choose)).erase t)
  else 1
termination_by S.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (h.choose_spec)
  · exact (Finset.card_erase_le).trans_lt (Finset.card_erase_lt_of_mem (h.choose_spec))

variable {b : ι → K} {Q : ι → ι → K}

theorem matching_empty : matching b Q ∅ = 1 := by
  rw [matching]
  simp

/-- The value obtained by resolving the vertex `s`. -/
def resolve (b : ι → K) (Q : ι → ι → K) (S : Finset ι) (s : ι) : K :=
  b s * matching b Q (S.erase s) + ∑ t ∈ S.erase s, Q s t * matching b Q ((S.erase s).erase t)

/-- The defining recursion. -/
theorem matching_choose {S : Finset ι} (h : S.Nonempty) :
    matching b Q S = resolve b Q S (h.choose) := by
  rw [matching, dite_eq_left h, resolve]
  congr 1
  exact Finset.sum_attach (S.erase (h.choose))
    (fun t => Q (h.choose) t * matching b Q ((S.erase (h.choose)).erase t))

/-- Two vertices resolved one after the other. -/
private def double (b : ι → K) (Q : ι → ι → K) (S : Finset ι) (m s : ι) : K :=
  b m * b s * matching b Q S + Q m s * matching b Q S +
    b m * ∑ x ∈ S, Q s x * matching b Q (S.erase x) +
    b s * ∑ t ∈ S, Q m t * matching b Q (S.erase t) +
    ∑ t ∈ S, ∑ x ∈ S.erase t, Q m t * Q s x * matching b Q ((S.erase t).erase x)

private theorem resolve_eq_double {S : Finset ι} {m s : ι} (hs : s ∈ S) (hms : m ≠ s)
    (ih : ∀ T : Finset ι, T.card < S.card → s ∈ T → matching b Q T = resolve b Q T s)
    (hm : m ∈ S) : resolve b Q S m = double b Q ((S.erase m).erase s) m s := by
  have hs1 : s ∈ S.erase m := Finset.mem_erase.mpr ⟨hms.symm, hs⟩
  have hc1 : (S.erase m).card < S.card := Finset.card_erase_lt_of_mem hm
  rw [resolve, ih _ hc1 hs1, resolve, ← Finset.add_sum_erase _ _ hs1]
  have h2 : ∀ t ∈ (S.erase m).erase s, Q m t * matching b Q ((S.erase m).erase t) =
      b s * (Q m t * matching b Q (((S.erase m).erase s).erase t)) +
        ∑ x ∈ ((S.erase m).erase s).erase t,
          Q m t * Q s x * matching b Q ((((S.erase m).erase s).erase t).erase x) := by
    intro t ht
    have hts : t ≠ s := Finset.ne_of_mem_erase ht
    have hs2 : s ∈ (S.erase m).erase t := Finset.mem_erase.mpr ⟨hts.symm, hs1⟩
    rw [ih _ ((Finset.card_erase_le).trans_lt hc1) hs2, resolve,
      Finset.erase_right_comm (a := t) (b := s)]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, double]
  ring

private theorem double_comm (hQ : ∀ s t, Q s t = Q t s) (S : Finset ι) (m s : ι) :
    double b Q S m s = double b Q S s m := by
  have h : ∑ t ∈ S, ∑ x ∈ S.erase t, Q m t * Q s x * matching b Q ((S.erase t).erase x) =
      ∑ x ∈ S, ∑ t ∈ S.erase x, Q s x * Q m t * matching b Q ((S.erase x).erase t) := by
    rw [Finset.sum_comm' (t' := S) (s' := fun x => S.erase x)
      (by intro x y; simp only [Finset.mem_erase]; tauto)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.erase_right_comm]
    ring
  rw [double, double, h, hQ m s]
  ring

/-- Every vertex can be resolved first. -/
theorem matching_eq (hQ : ∀ s t, Q s t = Q t s) {S : Finset ι} {s : ι} (hs : s ∈ S) :
    matching b Q S = b s * matching b Q (S.erase s) +
      ∑ t ∈ S.erase s, Q s t * matching b Q ((S.erase s).erase t) := by
  change _ = resolve b Q S s
  induction hn : S.card using Nat.strong_induction_on generalizing S s with
  | _ n ih =>
    subst hn
    have ih' : ∀ (s : ι) (T : Finset ι), T.card < S.card → s ∈ T →
        matching b Q T = resolve b Q T s := fun s T hT hsT => ih _ hT hsT rfl
    have hne : S.Nonempty := ⟨s, hs⟩
    rw [matching_choose hne]
    by_cases hm : hne.choose = s
    · rw [hm]
    · have h1 := resolve_eq_double hs hm (ih' s) (hne.choose_spec)
      have h2 := resolve_eq_double (hne.choose_spec) (Ne.symm hm) (ih' _) hs
      rw [h1, h2, double_comm hQ, Finset.erase_right_comm]

theorem matching_insert (hQ : ∀ s t, Q s t = Q t s) {S : Finset ι} {s : ι} (hs : s ∉ S) :
    matching b Q (insert s S) = b s * matching b Q S + ∑ t ∈ S, Q s t * matching b Q (S.erase t) := by
  rw [matching_eq hQ (Finset.mem_insert_self s S), Finset.erase_insert hs]

theorem matching_map {L : Type*} [CommRing L] (f : K →+* L) (hQ : ∀ s t, Q s t = Q t s)
    (S : Finset ι) :
    matching (fun i => f (b i)) (fun i j => f (Q i j)) S = f (matching b Q S) := by
  have hQ' : ∀ s t, f (Q s t) = f (Q t s) := fun s t => by rw [hQ]
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · simp only [matching_empty, map_one]
    · have hc := Finset.card_erase_lt_of_mem hs
      rw [matching_eq hQ' hs, matching_eq hQ hs, map_add, map_mul, map_sum, ih _ hc _ rfl]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, ih _ ((Finset.card_erase_le).trans_lt hc) _ rfl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
