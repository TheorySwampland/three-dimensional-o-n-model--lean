module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Base
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Seat

/-! A matching with at most two doubled labels and no self contraction admits a choice
of signs which gives opposite signs to the ends of every edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable {n : ℕ} {s D : Finset (Fin n)} {σ : Equiv.Perm (Fin n ×ₗ Bool)}

open Finset

/-- A planar colour direction, giving one of the two signed planar labels. -/
def direction (j : Fin N) (b : Bool) : Fin N → ℝ := Pi.single j (if b then 1 else -1)

theorem direction_unit (hij : i ≠ j) (b : Bool) :
    ∑ a ∈ univ.erase i, direction j b a ^ 2 = 1 := by
  rw [direction, sum_eq_single_of_mem j (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
    fun a _ haj => by rw [Pi.single_eq_of_ne haj, zero_pow two_ne_zero], Pi.single_eq_same]
  cases b <;> norm_num

theorem skew_direction (hij : i ≠ j) {b c : Bool} (h : b ≠ c) :
    skew i (direction j b) (direction j c) = 2 := by
  rw [skew, direction, direction, sum_eq_single_of_mem j (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
    fun a _ haj => by rw [Pi.single_eq_of_ne haj, zero_mul], Pi.single_eq_same, Pi.single_eq_same]
  cases b <;> cases c <;> norm_num at *

theorem two_signs (hD : D.card ≤ 2) :
    ∃ c : Fin n → Bool, ∀ k ∈ D, ∀ l ∈ D, k ≠ l → c k ≠ c l := by
  rcases hD.eq_or_lt with he | h
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he
    refine ⟨fun k => decide (k = a), ?_⟩
    simp [hab, hab.symm]
  · exact ⟨fun _ => false, fun k hk l hl h =>
      absurd (card_le_one.mp (by omega : D.card ≤ 1) k hk l hl) h⟩

/-- At a single label there is only one seat, which determines its partner. -/
theorem single_seat {p : Fin n ×ₗ Bool} (hp : p ∈ seats s D) (hn : (ofLex p).1 ∉ D) :
    toLex ((ofLex p).1, false) = p := by
  obtain ⟨⟨k, b⟩, rfl⟩ := toLex.surjective p
  cases b
  · rfl
  · exact absurd (mem_seats.mp hp) hn

/-- Extend signs from the doubled labels to a matching. -/
theorem signs_of_matching (hD : D.card ≤ 2) (hσ : σ ∈ matchings (seats s D)) :
    ∃ c : Fin n → Bool, ∀ p ∈ seats s D, (ofLex p).1 ≠ (ofLex (σ p)).1 →
      c (ofLex p).1 ≠ c (ofLex (σ p)).1 := by
  obtain ⟨b, hb⟩ := two_signs hD
  obtain ⟨hs, ht⟩ := mem_matchings.mp hσ
  let c (l : Fin n) : Bool :=
    if l ∈ D then b l else
      let k := (ofLex (σ (toLex (l, false)))).1
      if k ∈ D then !(b k) else decide (l < k)
  have hc (p) (hp : p ∈ seats s D) : c (ofLex p).1 =
      if (ofLex p).1 ∈ D then b (ofLex p).1 else
        if (ofLex (σ p)).1 ∈ D then !(b (ofLex (σ p)).1)
        else decide ((ofLex p).1 < (ofLex (σ p)).1) := by
    by_cases h : (ofLex p).1 ∈ D
    · simp [c, h]
    · simp [c, h, single_seat hp h]
  refine ⟨c, fun p hp hn => ?_⟩
  have hq := (ht (σ p)).mp fun he => (ht p).mpr hp (σ.injective he)
  rw [hc p hp, hc (σ p) hq, hs]
  by_cases hpD : (ofLex p).1 ∈ D
  · by_cases hqD : (ofLex (σ p)).1 ∈ D
    · simpa only [hpD, hqD, ite_true] using hb _ hpD _ hqD hn
    · simp [hpD, hqD]
  · by_cases hqD : (ofLex (σ p)).1 ∈ D
    · simp [hpD, hqD]
    · rcases lt_or_gt_of_ne hn with h | h <;> simp [hpD, hqD, h, not_lt_of_ge h.le]

/-- A matching can be read in a single plane when its nonzero edges cross two sign classes.
Only the positions, not the individual seats, are assigned signs. -/
def CanSign (r : Fin n → Fin n → ℝ) (s D : Finset (Fin n)) : Prop :=
  ∀ σ ∈ matchings (seats s D), ∃ c : Fin n → Bool, ∀ p ∈ seats s D,
    r (ofLex p).1 (ofLex (σ p)).1 ≠ 0 → c (ofLex p).1 ≠ c (ofLex (σ p)).1

theorem canSign_two {f : Fin n → Fin N → ℝ}
    (hf : ∀ l ∈ D, ∑ a ∈ univ.erase i, f l a ^ 2 = 1) (hD : D.card ≤ 2) :
    CanSign (fun k l => skew i (f k) (f l)) s D := by
  intro σ hσ
  obtain ⟨c, hc⟩ := signs_of_matching hD hσ
  obtain ⟨-, ht⟩ := mem_matchings.mp hσ
  refine ⟨c, fun p hp h => hc p hp fun he => ?_⟩
  have hq := (ht (σ p)).mp fun e => (ht p).mpr hp (σ.injective e)
  by_cases hm : (ofLex p).1 ∈ D
  · apply h
    rw [← he]
    exact skew_self (hf _ hm)
  · exact (ht p).mpr hp (by
      rw [← single_seat hq (he ▸ hm), ← he, single_seat hp hm])

/-- For a matching across two sign classes each nonzero contraction is bounded by the
corresponding planar contraction. -/
theorem edgeProd_le_sign (hij : i ≠ j) {r : Fin n → Fin n → ℝ}
    (hr : ∀ k l, 0 ≤ r k l ∧ r k l ≤ 2) (hσ : σ ∈ matchings (seats s D))
    {c : Fin n → Bool} (hc : ∀ p ∈ seats s D, r (ofLex p).1 (ofLex (σ p)).1 ≠ 0 →
      c (ofLex p).1 ≠ c (ofLex (σ p)).1) :
    edgeProd (fun p q => r (ofLex p).1 (ofLex q).1 / 2) σ ≤
      edgeProd (fun p q => skew i (direction j (c (ofLex p).1))
        (direction j (c (ofLex q).1)) / 2) σ := by
  rw [edgeProd, edgeProd]
  refine prod_le_prod₀ (fun _ _ => div_nonneg (hr _ _).1 zero_le_two) fun p hp => ?_
  have hm := ((mem_matchings.mp hσ).2 p).mp (mem_filter.mp hp).2.ne'
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  by_cases he : r (ofLex p).1 (ofLex (σ p)).1 = 0
  · rw [he]
    exact (skew_bounds (direction_unit hij _).le (direction_unit hij _).le).1
  · rw [skew_direction hij (hc p hm he)]
    exact (hr _ _).2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
