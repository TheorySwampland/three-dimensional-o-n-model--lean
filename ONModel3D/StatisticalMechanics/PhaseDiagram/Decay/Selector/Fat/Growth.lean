module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Wheel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Discrete

/-! The sum over all cycles and over the places of the marks in one tube grows like the
factorial of the number of the marks, lemma six of decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset Function
open Tube (places mem_places)

variable {V X : Type} [Fintype V] [DecidableEq V] [DecidableEq X] {w : X → X → ℝ}

theorem sum_places {R : Type*} [AddCommMonoid R] {s : V → Finset X} {T : Finset V} {k : V}
    (hk : k ∉ T) (x : V → X) (f : (V → X) → R) : ∑ z ∈ places s (insert k T) x, f z =
      ∑ z ∈ places s T x, ∑ y ∈ s k, f (update z k y) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => update p.1 k p.2) (fun z => (update z k (x k), z k)) ?_ ?_ ?_ ?_
    fun _ _ => rfl
  · rintro ⟨z, y⟩ hp
    obtain ⟨hz, hy⟩ := mem_product.mp hp
    refine mem_places.mpr fun v => ?_
    by_cases hv : v = k
    · subst hv; simpa using hy
    · simpa [hv] using mem_places.mp hz v
  · intro z hz
    refine mem_product.mpr ⟨mem_places.mpr fun v => ?_, (mem_places.mp hz k).1 (mem_insert_self _ _)⟩
    by_cases hv : v = k
    · subst hv; simp [hk]
    · simpa [hv] using mem_places.mp hz v
  · rintro ⟨z, y⟩ hp
    have h1 : z k = x k := (mem_places.mp (mem_product.mp hp).1 k).2 hk
    simp [← h1]
  · intro z _
    simp

omit [DecidableEq X] in
theorem ring_congr {S : Finset V} {z z' : V → X} (h : ∀ v ∈ S, z v = z' v) :
    ring w z S = ring w z' S :=
  sum_congr rfl fun σ hσ => prod_congr rfl fun v hv => by
    rw [h v hv, h _ (Circle.mover_mem (Circle.mem_wheels.mp hσ).1 hv)]

open scoped Classical in
/-- The sum over the places of the marks in `T`. -/
theorem ring_sum (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (ht : ∀ x y y', x ≠ y → y ≠ y' → x ≠ y' → w x y * w y y' ≤ w x y' * (w x y + w y y'))
    {s : V → Finset X} {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {C : ℝ}
    (hC : ∀ v x, c v * ∑ y ∈ s v, w x y ≤ C) {S : Finset V} (hS : S.Nontrivial) {T : Finset V}
    (hT : Disjoint S T) (x : V → X) :
    (∏ v ∈ T, c v) * ∑ z ∈ places s T x, (if Set.InjOn z (S ∪ T : Finset V) then ring w z (S ∪ T) else 0) ≤
      ring w x S * ((2 * C) ^ T.card * (S.card.ascFactorial T.card : ℕ)) := by
  induction T using Finset.induction_on with
  | empty =>
    have h1 : places s ∅ x = {x} := by
      ext z
      rw [mem_places, mem_singleton]
      exact ⟨fun h => funext fun v => (h v).2 (notMem_empty v), fun h v => by simp [h]⟩
    rw [h1, sum_singleton, union_empty, prod_empty, one_mul]
    split_ifs
    · simp
    · simpa using ring_nonneg hw x S
  | insert k T hk ih =>
    obtain ⟨hkS, hST⟩ := disjoint_insert_right.mp hT
    have hkR : k ∉ S ∪ T := fun h => (mem_union.mp h).elim hkS hk
    have hR : (S ∪ T).Nontrivial := hS.mono subset_union_left
    have h1 (z : V → X) : c k * ∑ y ∈ s k, (if Set.InjOn (update z k y) (S ∪ insert k T : Finset V) then
        ring w (update z k y) (S ∪ insert k T) else 0) ≤
          (if Set.InjOn z (S ∪ T : Finset V) then ring w z (S ∪ T) else 0) *
            (2 * C * (S ∪ T).card) := by
      rw [union_insert]
      have hagree (y : X) : ∀ v ∈ S ∪ T, update z k y v = z v := fun v hv =>
        update_of_ne (fun h : v = k => hkR (h ▸ hv)) _ _
      by_cases hz : Set.InjOn z (S ∪ T : Finset V)
      · rw [ite_eq_left hz]
        have h2 (y : X) : (if Set.InjOn (update z k y) (insert k (S ∪ T) : Finset V) then
            ring w (update z k y) (insert k (S ∪ T)) else 0) ≤
              ring w z (S ∪ T) * (2 * ∑ l ∈ S ∪ T, w (z l) y) := by
          split_ifs with h
          · refine (ring_insert hw hs ht h hkR hR).trans_eq ?_
            rw [ring_congr (hagree y), update_self]
            congr 2
            exact sum_congr rfl fun l hl => by rw [hagree y l hl]
          · exact mul_nonneg (ring_nonneg hw _ _) (mul_nonneg zero_le_two (sum_nonneg fun _ _ => hw _ _))
        refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => h2 y) (hc k)).trans ?_
        rw [← mul_sum, ← mul_sum, sum_comm]
        have h3 : c k * ∑ l ∈ S ∪ T, ∑ y ∈ s k, w (z l) y ≤ (S ∪ T).card * C := by
          rw [mul_sum]
          exact (sum_le_sum fun l _ => hC k (z l)).trans_eq (by rw [sum_const, nsmul_eq_mul])
        calc _ = ring w z (S ∪ T) * 2 * (c k * ∑ l ∈ S ∪ T, ∑ y ∈ s k, w (z l) y) := by ring
          _ ≤ ring w z (S ∪ T) * 2 * ((S ∪ T).card * C) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg (ring_nonneg hw _ _) zero_le_two)
          _ = _ := by ring
      · rw [ite_eq_right hz, zero_mul]
        refine le_of_eq (mul_eq_zero_of_right _ (sum_eq_zero fun y _ => ite_eq_right fun h => hz ?_))
        intro a ha b hb hab
        exact h (by simpa using Or.inr ha) (by simpa using Or.inr hb)
          (by rw [hagree y a ha, hagree y b hb, hab])
    rw [prod_insert hk, sum_places hk, mul_comm (c k), mul_assoc, mul_sum]
    have h0 : 0 ≤ ∏ v ∈ T, c v := prod_nonneg fun v _ => hc v
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => h1 z) h0).trans ?_
    rw [← sum_mul, ← mul_assoc]
    have hC0 : 0 ≤ C := by
      obtain ⟨v, _⟩ := hS.nonempty
      exact (mul_nonneg (hc v) (sum_nonneg fun _ _ => hw _ _)).trans (hC v (x v))
    refine (mul_le_mul_of_nonneg_right (ih hST) (by positivity)).trans_eq ?_
    rw [card_insert_of_notMem hk, card_union_of_disjoint hST, pow_succ, Nat.ascFactorial_succ]
    push_cast
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
