module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Merge

/-! The edges of a permutation inside a set of points with small distances: either all points
lie on one path of the permutation, or the product of the inverse lengths gains a logarithm,
non-gaussianity/plateau/prism.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset
open scoped Classical

variable {V ι : Type*} [Fintype V] {d : V → V → ℝ} {nx : V → Option V} {A B C : Finset V}
  {l η : ℝ} {J : Finset ι} {w : ι → V → V → ℝ}

theorem status_join (h : Pays J w η d) (hne : ∀ i, nx i ≠ some i)
    (hdeg : ∀ k ≤ Fintype.card (V × V), ∀ i, degree nx (part d k i) + 1 ≤ (part d k i).card)
    (k : Fin (Fintype.card (V × V))) (hs : ¬ stage d k (pairs d k).1 (pairs d k).2)
    (hA : Status J w η d nx k (part d k (pairs d k).1))
    (hB : Status J w η d nx k (part d k (pairs d k).2)) :
    Status J w η d nx (k + 1) (part d k (pairs d k).1 ∪ part d k (pairs d k).2) := by
  set a := (pairs d k).1 with had
  set b := (pairs d k).2 with hbd
  have hab : a ≠ b := fun he => hs (he ▸ (stage d k).refl a)
  have hl : 0 < d a b := h.pos a b hab
  have hd := part_disjoint hs
  have hu : degree nx (part d k a ∪ part d k b) + 1 ≤ (part d k a ∪ part d k b).card := by
    have h1 := hdeg (k + 1) k.isLt a
    rwa [part_succ_join (.inl ((stage d k).refl a))] at h1
  have hdA := hdeg k k.isLt.le a
  have hdB := hdeg k k.isLt.le b
  set A := part d k a with hAd
  set B := part d k b with hBd
  have ha : a ∈ A := self_mem_part _ a
  have hb : b ∈ B := self_mem_part _ b
  have hpos (i j : V) (hij : nx i = some j) : 0 < d i j :=
    h.pos i j fun he => hne i (he ▸ hij)
  have hw0 (C : Finset V) : 0 ≤ weight d nx C := (weight_pos hpos C).le
  have hpast : Past d k (d a b) := ⟨hl, fun m hm => pairs_mono d (Fin.le_iff_val_le_val.mpr hm.le)⟩
  have hnext (l : ℝ) (hl : Past d (k + 1) l) : d a b ≤ l := hl.2 k (Nat.lt_succ_self _)
  have hlen (i) (hi : i ∈ A) (j) (hj : j ∈ B) : d a b ≤ d i j ∧ d a b ≤ d j i := by
    have h1 : ¬ stage d k i j := fun h2 => hs ((stage d k).trans (mem_part.mp hi)
      ((stage d k).trans h2 ((stage d k).symm (mem_part.mp hj))))
    exact ⟨le_of_stage h1, h.symm i j ▸ le_of_stage h1⟩
  obtain ⟨x, hx, hw, hcross⟩ := union_le hl hpos hlen hd
  have hcard : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hd
  refine ⟨fun s hs' l' hl' => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hdA
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hdB
    have h1 := pow_shift hl (s := p + q) (t := s) (x := x) (by omega)
    have h2 := join_le h.inverse_nonneg k hd ha hb
    have h3 := hA.1 p hp.symm _ hpast
    have h4 := hB.1 q hq.symm _ hpast
    have h5 (C : Finset V) := trees_nonneg h.inverse_nonneg k C
    calc weight d nx (A ∪ B) ≤ (trees (inverse d) k A * d a b ^ p) *
          (trees (inverse d) k B * d a b ^ q) * (d a b)⁻¹ ^ x := hw.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 (hw0 B)
              (mul_nonneg (h5 A) (by positivity))) (by positivity))
      _ = trees (inverse d) k A * inverse d a b * trees (inverse d) k B * d a b ^ s := by
          rw [inverse]
          linear_combination trees (inverse d) k A * trees (inverse d) k B * h1 +
            trees (inverse d) k A * trees (inverse d) k B * (d a b)⁻¹ ^ x *
              (pow_add (d a b) p q).symm
      _ ≤ _ := mul_le_mul h2 (pow_le_pow_left₀ hl.le (hnext l' hl') s) (by positivity)
          (trees_nonneg h.inverse_nonneg _ _)
  · rcases hA.2 with hTA | hFA
    · rcases hB.2 with hTB | hFB
      · have hx1 : x ≤ 1 := by
          have := hTA.1
          have := hTB.1
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx1 with rfl | rfl
        · refine .inr (.inl ⟨k, Nat.lt_succ_self _, A, B, a, ha, b, hb, hd, rfl, hl, hnext,
            fun s hs' => ?_⟩)
          have h1 := hTA.1
          have h2 := hTB.1
          obtain rfl : s = 1 := by omega
          refine ⟨le_rfl, ?_⟩
          have h3 := hA.1 0 (by omega) _ hpast
          have h4 := hB.1 0 (by omega) _ hpast
          rw [pow_zero, mul_one] at h3 h4
          rw [pow_zero, mul_one] at hw
          rw [Nat.sub_self, pow_zero, mul_one]
          exact hw.trans (mul_le_mul h3 h4 (hw0 B) (trees_nonneg h.inverse_nonneg _ _))
        · refine .inl ⟨by have := hTA.1; have := hTB.1; omega, ?_⟩
          obtain ⟨i, j, hij, hc⟩ := hcross one_ne_zero
          have hr : Relation.EqvGen (fun i j => nx i = some j) i j := .rel _ _ hij
          have h1 : ∀ u ∈ A, ∀ v ∈ B, Relation.EqvGen (fun i j => nx i = some j) u v := by
            intro u hu v hv
            rcases hc with ⟨hi, hj⟩ | ⟨hi, hj⟩
            · exact (hTA.2 u hu i hi).trans _ _ _ (hr.trans _ _ _ (hTB.2 j hj v hv))
            · exact (hTA.2 u hu j hj).trans _ _ _ ((hr.symm _ _).trans _ _ _
                (hTB.2 i hi v hv))
          intro u hu v hv
          rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
          exacts [hTA.2 u hu v hv, h1 u hu v hv, (h1 v hv u hu).symm _ _, hTB.2 u hu v hv]
      · have h1 := gained_join h hd.symm hb ha (h.symm a b ▸ hpast)
          (fun l hl => h.symm a b ▸ hnext l hl) hFB hdB hdA hA.1 (x := x)
          (by rw [union_comm, hx]; ring)
          (by rw [union_comm, h.symm b a, mul_comm (weight d nx B)]; exact hw) hw0
        rw [union_comm] at h1
        exact .inr (.inr h1)
    · exact .inr (.inr (gained_join h hd ha hb hpast hnext hFA hdA hdB hB.1 hx hw hw0))

theorem status (h : Pays J w η d) (hne : ∀ i, nx i ≠ some i)
    (hdeg : ∀ k ≤ Fintype.card (V × V), ∀ i, degree nx (part d k i) + 1 ≤ (part d k i).card) :
    ∀ k ≤ Fintype.card (V × V), ∀ i, Status J w η d nx k (part d k i) := by
  intro k
  induction k with
  | zero =>
    intro _ i
    have h0 : degree nx {i} = 0 := by
      have h1 := hdeg 0 (Nat.zero_le _) i
      rw [part_zero, card_singleton] at h1
      omega
    have h1 : weight d nx {i} = 1 := by
      rw [weight, prod_singleton, edge]
      rcases h' : nx i with _ | j
      · rfl
      · have : j ≠ i := fun he => hne i (he ▸ h')
        simp [this]
    rw [part_zero]
    refine ⟨fun s hs l _ => ?_, .inl ⟨by rw [h0, card_singleton], fun a ha b hb => ?_⟩⟩
    · rw [h0, card_singleton] at hs
      obtain rfl : s = 0 := by omega
      simp [h1, trees]
    · rw [mem_singleton.mp ha, mem_singleton.mp hb]
      exact .refl _
  | succ k ih =>
    intro hk i
    let m : Fin (Fintype.card (V × V)) := ⟨k, hk⟩
    have ih := ih (by omega)
    by_cases hs : stage d m (pairs d m).1 (pairs d m).2
    · rw [show k + 1 = (m : ℕ) + 1 from rfl, part_succ_same hs]
      exact (ih i).mono h
    · by_cases hi : stage d m i (pairs d m).1 ∨ stage d m i (pairs d m).2
      · rw [show k + 1 = (m : ℕ) + 1 from rfl, part_succ_join hi]
        exact status_join h hne hdeg m hs (ih _) (ih _)
      · rw [not_or] at hi
        rw [show k + 1 = (m : ℕ) + 1 from rfl, part_succ_other hi.1 hi.2]
        exact (ih i).mono h

/-- The bound by trees, and the gain unless all points lie on one path. -/
theorem weight_le [Nonempty V] (h : Pays J w η d) (hne : ∀ i, nx i ≠ some i)
    (hdeg : ∀ k ≤ Fintype.card (V × V), ∀ i, degree nx (part d k i) + 1 ≤ (part d k i).card)
    {M : ℝ} (hM : ∀ a b, d a b ≤ M) (hM1 : M ≤ 1) :
    weight d nx univ ≤ trees (inverse d) (Fintype.card (V × V)) univ ∧
      (Tight nx univ ∨ weight d nx univ ≤ trees (inverse d) (Fintype.card (V × V)) univ * M +
        η * ∑ t ∈ J, trees (w t) (Fintype.card (V × V)) univ) := by
  have hi := Classical.arbitrary V
  have hS := status h hne hdeg _ le_rfl hi
  have hu := hdeg _ le_rfl hi
  rw [part_top] at hS hu
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hu
  have hp : Past d (Fintype.card (V × V)) 1 := ⟨one_pos, fun m _ => (hM _ _).trans hM1⟩
  have hT (n : ℕ) (C : Finset V) := trees_nonneg h.inverse_nonneg n C
  have hG : 0 ≤ η * ∑ t ∈ J, trees (w t) (Fintype.card (V × V)) univ :=
    mul_nonneg h.small (sum_nonneg fun t _ => trees_nonneg (h.nonneg t) _ _)
  have hM0 : 0 ≤ M := (h.zero hi).symm.le.trans (hM hi hi)
  refine ⟨by simpa using hS.1 s hs.symm 1 hp, hS.2.imp id ?_⟩
  rintro (⟨m, hm, A, B, a, ha, b, hb, h1, h2, h3, h4, h5⟩ | hF)
  · obtain ⟨hs1, h5⟩ := h5 s hs.symm
    refine le_trans ?_ (le_add_of_nonneg_right hG)
    have h6 : d a b ^ (s - 1) = inverse d a b * d a b ^ s := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hs1
      rw [inverse, Nat.add_sub_cancel, pow_succ]
      field_simp
    have h7 : d a b ^ s ≤ M := by
      refine (pow_le_pow_left₀ h3.le (hM a b) s).trans ?_
      exact (pow_le_pow_of_le_one hM0 hM1 hs1).trans_eq (pow_one M)
    rw [h6] at h5
    calc _ ≤ _ := h5
      _ = trees (inverse d) m A * inverse d a b * trees (inverse d) m B * d a b ^ s := by ring
      _ ≤ _ := by
        refine mul_le_mul ?_ h7 (by positivity) (hT _ _)
        rw [h2]
        exact (join_le h.inverse_nonneg m h1 ha hb).trans (trees_monotone h.inverse_nonneg _ hm)
  · have h1 := hF s hs.symm 1 hp
    rw [one_pow, mul_one] at h1
    exact h1.trans (le_add_of_nonneg_left (mul_nonneg (hT _ _) hM0))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
