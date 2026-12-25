module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Edge

/-! The product of the inverse lengths of the edges of a permutation is at most a sum over
trees, non-gaussianity/plateau/prism.md. The components are joined in the order of the
distances. A component with less than the largest number of edges gains the ratio of the length
at which it was formed to the length at which it is joined to another one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset
open scoped Classical

variable {V ι : Type*} [Fintype V] {d : V → V → ℝ} {nx : V → Option V} {A B C : Finset V}
  {l η : ℝ} {k : ℕ} {J : Finset ι} {w : ι → V → V → ℝ}

/-- The inverse distance. -/
def inverse (d : V → V → ℝ) (a b : V) : ℝ := (d a b)⁻¹

/-- A positive bound for the lengths of the first `k` pairs. -/
def Past (d : V → V → ℝ) (k : ℕ) (l : ℝ) : Prop :=
  0 < l ∧ ∀ m : Fin (Fintype.card (V × V)), m.val < k → d (pairs d m).1 (pairs d m).2 ≤ l

theorem Past.mono (h : Past d (k + 1) l) : Past d k l := ⟨h.1, fun m hm => h.2 m (by omega)⟩

/-- All points of the component lie on one path of the permutation. -/
def Tight (nx : V → Option V) (C : Finset V) : Prop :=
  degree nx C + 1 = C.card ∧ ∀ i ∈ C, ∀ j ∈ C, Relation.EqvGen (fun i j => nx i = some j) i j

/-- The bound by trees. -/
def Plain (d : V → V → ℝ) (nx : V → Option V) (k : ℕ) (C : Finset V) : Prop :=
  ∀ s, degree nx C + 1 + s = C.card → ∀ l, Past d k l →
    weight d nx C ≤ trees (inverse d) k C * l ^ s

/-- A component with a missing edge, with the last join in evidence. -/
def Fresh (d : V → V → ℝ) (nx : V → Option V) (k : ℕ) (C : Finset V) : Prop :=
  ∃ m < k, ∃ A B : Finset V, ∃ a ∈ A, ∃ b ∈ B, Disjoint A B ∧ C = A ∪ B ∧ 0 < d a b ∧
    (∀ l, Past d k l → d a b ≤ l) ∧ ∀ s, degree nx C + 1 + s = C.card → 1 ≤ s ∧
      weight d nx C ≤ trees (inverse d) m A * trees (inverse d) m B * d a b ^ (s - 1)

/-- The bound by the trees with the larger weights. -/
def Gained (J : Finset ι) (w : ι → V → V → ℝ) (η : ℝ) (d : V → V → ℝ) (nx : V → Option V) (k : ℕ)
    (C : Finset V) : Prop :=
  ∀ s, degree nx C + 1 + s = C.card → ∀ l, Past d k l →
    weight d nx C ≤ η * (∑ t ∈ J, trees (w t) k C) * l ^ s

/-- The invariant of the joining. -/
def Status (J : Finset ι) (w : ι → V → V → ℝ) (η : ℝ) (d : V → V → ℝ) (nx : V → Option V) (k : ℕ)
    (C : Finset V) : Prop :=
  Plain d nx k C ∧ (Tight nx C ∨ Fresh d nx k C ∨ Gained J w η d nx k C)

/-- The larger weights pay for two lengths in a given order. -/
structure Pays (J : Finset ι) (w : ι → V → V → ℝ) (η : ℝ) (d : V → V → ℝ) : Prop where
  symm : ∀ a b, d a b = d b a
  pos : ∀ a b, a ≠ b → 0 < d a b
  zero : ∀ a, d a a = 0
  small : 0 ≤ η
  larger : ∀ t a b, inverse d a b ≤ w t a b
  turn : ∀ t a b, w t a b = w t b a
  gain : ∀ a b a' b', a ≠ b → a' ≠ b' → d a b ≤ d a' b' →
    ∃ t ∈ J, (d a' b')⁻¹ ^ 2 ≤ η * (w t a b * w t a' b')

variable (h : Pays J w η d)
include h

omit [Fintype V] in
theorem Pays.inverse_nonneg (a b : V) : 0 ≤ inverse d a b := by
  rw [inverse, inv_nonneg]
  by_cases hab : a = b
  · rw [hab, h.zero]
  · exact (h.pos a b hab).le

omit [Fintype V] in
theorem Pays.nonneg (t : ι) (a b : V) : 0 ≤ w t a b := (h.inverse_nonneg a b).trans (h.larger t a b)

theorem Status.mono (hC : Status J w η d nx k C) : Status J w η d nx (k + 1) C := by
  refine ⟨fun s hs l hl => (hC.1 s hs l hl.mono).trans (mul_le_mul_of_nonneg_right
    (trees_le_succ h.inverse_nonneg k C) (pow_nonneg hl.1.le s)), hC.2.imp id (Or.imp ?_ ?_)⟩
  · rintro ⟨m, hm, A, B, a, ha, b, hb, h1, h2, h3, h4, h5⟩
    exact ⟨m, by omega, A, B, a, ha, b, hb, h1, h2, h3, fun l hl => h4 l hl.mono, h5⟩
  · intro hG s hs l hl
    refine (hG s hs l hl.mono).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum fun t _ => trees_le_succ (h.nonneg t) k C) h.small) (pow_nonneg hl.1.le s))

omit h in
theorem pow_shift (hl : 0 < l) {s t x : ℕ} (hs : t + x = s + 1) : l ^ s * l⁻¹ ^ x = l⁻¹ * l ^ t := by
  have h1 : l ^ t * l ^ x = l ^ s * l := by rw [← pow_add, hs, pow_succ]
  have h2 : l ^ x * l⁻¹ ^ x = 1 := by rw [← mul_pow, mul_inv_cancel₀ hl.ne', one_pow]
  have h3 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
  linear_combination -(l⁻¹ * l⁻¹ ^ x) * h1 + l⁻¹ * l ^ t * h2 - l ^ s * l⁻¹ ^ x * h3

/-- A component with a gain or with a missing edge gains when it is joined. -/
theorem gained_join {a b : V} (hd : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) (hl : Past d k (d a b))
    (hnext : ∀ l, Past d (k + 1) l → d a b ≤ l) (hA : Fresh d nx k A ∨ Gained J w η d nx k A)
    (hdA : degree nx A + 1 ≤ A.card) (hdB : degree nx B + 1 ≤ B.card) (hB : Plain d nx k B) {x : ℕ}
    (hx : degree nx (A ∪ B) = degree nx A + degree nx B + x)
    (hw : weight d nx (A ∪ B) ≤ weight d nx A * weight d nx B * (d a b)⁻¹ ^ x)
    (hwp : ∀ C, 0 ≤ weight d nx C) : Gained J w η d nx (k + 1) (A ∪ B) := by
  intro s hs l' hl'
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hdA
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hdB
  rw [card_union_of_disjoint hd, hx] at hs
  have hl0 := hl.1
  have hB := hB q hq.symm _ hl
  have hT (t : ι) (n : ℕ) (C : Finset V) := trees_nonneg (h.nonneg t) n C
  have hI (n : ℕ) (C : Finset V) := trees_nonneg h.inverse_nonneg n C
  have hstep (t : ι) : trees (w t) k A * w t a b * trees (inverse d) k B ≤
      trees (w t) (k + 1) (A ∪ B) :=
    (mul_le_mul_of_nonneg_left (trees_mono h.inverse_nonneg (h.larger t) k B)
      (mul_nonneg (hT t k A) (h.nonneg t a b))).trans (join_le (h.nonneg t) k hd ha hb)
  have hpow : d a b ^ s ≤ l' ^ s := pow_le_pow_left₀ hl0.le (hnext l' hl') s
  suffices hs' : weight d nx (A ∪ B) ≤
      η * (∑ t ∈ J, trees (w t) (k + 1) (A ∪ B)) * d a b ^ s from
    hs'.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg h.small (sum_nonneg fun t _ => hT t _ _)))
  rcases hA with ⟨m, hm, A', B', a', ha', b', hb', h1, h2, h3, h4, h5⟩ | hG
  · obtain ⟨hp1, h5⟩ := h5 p hp.symm
    have hab' : a' ≠ b' := fun he => disjoint_left.mp h1 ha' (he ▸ hb')
    have hab : a ≠ b := fun he => disjoint_left.mp hd ha (he ▸ hb)
    obtain ⟨t, ht, hg⟩ := h.gain a' b' a b hab' hab (h4 _ hl)
    have h6 : trees (inverse d) m A' * w t a' b' * trees (inverse d) m B' ≤ trees (w t) k A := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (trees_mono h.inverse_nonneg (h.larger t) m A')
        (h.nonneg t _ _)) (trees_mono h.inverse_nonneg (h.larger t) m B') (hI _ _)
          (mul_nonneg (hT t _ _) (h.nonneg t _ _))).trans ?_
      rw [h2]
      exact (join_le (h.nonneg t) m h1 ha' hb').trans (trees_monotone (h.nonneg t) _ hm)
    have h7 : d a' b' ^ (p - 1) ≤ d a b ^ (p - 1) := pow_le_pow_left₀ h3.le (h4 _ hl) _
    have h8 : d a b ^ (p - 1 + q) * (d a b)⁻¹ ^ x = (d a b)⁻¹ ^ 2 * d a b ^ s := by
      have h9 := pow_shift hl0 (s := p - 1 + q + 1) (t := s) (x := x) (by omega)
      rw [pow_succ] at h9
      have h10 : d a b * (d a b)⁻¹ = 1 := mul_inv_cancel₀ hl0.ne'
      linear_combination (d a b)⁻¹ * h9 - d a b ^ (p - 1 + q) * (d a b)⁻¹ ^ x * h10
    set T := trees (inverse d) m A' * trees (inverse d) m B' with hTd
    have hT0 : 0 ≤ T := mul_nonneg (hI _ _) (hI _ _)
    calc weight d nx (A ∪ B) ≤ (T * d a b ^ (p - 1)) * (trees (inverse d) k B * d a b ^ q) *
          (d a b)⁻¹ ^ x := hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul (h5.trans
            (mul_le_mul_of_nonneg_left h7 hT0)) hB (hwp B) (mul_nonneg hT0 (by positivity)))
              (by positivity))
      _ = T * trees (inverse d) k B * (d a b)⁻¹ ^ 2 * d a b ^ s := by
          have : d a b ^ (p - 1) * d a b ^ q = d a b ^ (p - 1 + q) := (pow_add _ _ _).symm
          linear_combination T * trees (inverse d) k B * (d a b)⁻¹ ^ x * this +
            T * trees (inverse d) k B * h8
      _ ≤ T * trees (inverse d) k B * (η * (w t a' b' * w t a b)) * d a b ^ s := by
          gcongr
          exact mul_nonneg hT0 (hI _ _)
      _ = η * ((trees (inverse d) m A' * w t a' b' * trees (inverse d) m B') * w t a b *
            trees (inverse d) k B) * d a b ^ s := by rw [hTd]; ring
      _ ≤ η * (∑ t ∈ J, trees (w t) (k + 1) (A ∪ B)) * d a b ^ s := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h.small) (by positivity)
          refine le_trans ?_ (single_le_sum (f := fun t => trees (w t) (k + 1) (A ∪ B))
            (fun t _ => hT t _ _) ht)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (h.nonneg t _ _))
            (hI _ _)).trans (hstep t)
  · have hG := hG p hp.symm _ hl
    have h8 := pow_shift hl0 (s := p + q) (t := s) (x := x) (by omega)
    have hS : 0 ≤ ∑ t ∈ J, trees (w t) k A := sum_nonneg fun t _ => hT t _ _
    calc weight d nx (A ∪ B) ≤ (η * (∑ t ∈ J, trees (w t) k A) * d a b ^ p) *
          (trees (inverse d) k B * d a b ^ q) * (d a b)⁻¹ ^ x := hw.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul hG hB (hwp B)
              (mul_nonneg (mul_nonneg h.small hS) (by positivity))) (by positivity))
      _ = η * (∑ t ∈ J, trees (w t) k A * inverse d a b * trees (inverse d) k B) * d a b ^ s := by
          rw [← sum_mul, ← sum_mul, inverse]
          linear_combination η * (∑ t ∈ J, trees (w t) k A) * trees (inverse d) k B * h8 +
            η * (∑ t ∈ J, trees (w t) k A) * trees (inverse d) k B * (d a b)⁻¹ ^ x *
              (pow_add (d a b) p q).symm
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_)
            h.small) (by positivity)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.larger t a b) (hT t _ _))
            (hI _ _)).trans (hstep t)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
