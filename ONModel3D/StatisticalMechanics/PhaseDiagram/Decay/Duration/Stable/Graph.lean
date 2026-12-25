module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Reading

/-! The Rayleigh inequality for the tables of labels with fixed signs on a finite
ferromagnetic graph, reconnect/exchange.md. The tables are homogeneous by charge
balance and nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable

open Finset
open LayerBridge.Capacity (exchange)
open Product (table ray rays sheared sheared_causal admits_exchange ray_causal rays_causal
  table_nonneg table_zero)

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {L : Type} [DecidableEq L] {w : L → I → ℝ} {s : L → Bool}
  {D M : Multiset (I → ℝ)} {Q S : Finset L} {b : L}

theorem part_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hw : ∀ l, 0 ≤ w l) (hD : ∀ f ∈ D, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) (Q S : Finset L) : 0 ≤ part u v J i j w s D M Q S := by
  refine table_nonneg hij hJ (fun f hf => ?_) fun f hf => ?_
  · rcases Multiset.mem_add.mp hf with h | h
    · exact hD f h
    · obtain ⟨l, _, rfl⟩ := Multiset.mem_map.mp h
      exact hw l
  · rcases Multiset.mem_add.mp hf with h | h
    · exact hM f h
    · obtain ⟨l, _, rfl⟩ := Multiset.mem_map.mp h
      exact hw l

/-- A nonzero table fixes the number of selected labels. -/
theorem part_card (hij : i ≠ j) (hS : S ⊆ Q) (h : part u v J i j w s D M Q S ≠ 0) :
    S.card = M.card + (Q.filter fun l => s l = false).card - D.card := by
  have hc : (D + (S.filter fun l => s l = true).val.map w).card =
      (M + ((Q \ S).filter fun l => s l = false).val.map w).card := by
    by_contra hn
    exact h (table_zero hij hn)
  rw [Multiset.card_add, Multiset.card_add, Multiset.card_map, Multiset.card_map, card_val,
    card_val] at hc
  have h1 := card_filter_add_card_filter_not (s := S) (fun l => s l = true)
  simp only [Bool.not_eq_true] at h1
  have h2 : (Q.filter fun l => s l = false).card =
      (S.filter fun l => s l = false).card + ((Q \ S).filter fun l => s l = false).card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
      union_sdiff_of_subset hS]
  omega

omit [Fintype I] [DecidableEq L] in
theorem slot_causal (hij : i ≠ j) (hw : ∀ l, 0 ≤ w l) (x : L → ℝ) (l : L) :
    (slot i j w s x l).2 ∈ LeeYang.causal I i := by
  unfold slot
  split
  · exact ray_causal hij (hw l) (by simp)
  · exact ray_causal hij (hw l) (by simp)

variable [Fintype L] [Nonempty I]

/-- The Rayleigh inequality of two labels, with the remaining labels as first order factors. -/
theorem rayleigh_part (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hw : ∀ l, 0 ≤ w l)
    (hD : ∀ f ∈ D, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) :
    Rayleigh (part u v J i j w s D M univ) := by
  induction D using Quotient.inductionOn with | _ P
  induction M using Quotient.inductionOn with | _ K
  change Rayleigh (part u v J i j w s (P : Multiset (I → ℝ)) (K : Multiset (I → ℝ)) univ)
  intro a b x hab hx
  let Q := (univ \ {a, b} : Finset L)
  have hQ : insert a (insert b Q) = univ := by
    ext l
    simp only [Q, mem_insert, mem_sdiff, mem_univ, mem_singleton, true_and, iff_true]
    tauto
  have ha : a ∉ insert b Q := by simp [Q, hab]
  have hb : b ∉ Q := by simp [Q]
  have hb' : a ∉ Q := by simp [Q]
  let G (k) := sheared (exchange (N := N) u v J) i (Q.toList.map (slot i j w s x)) k
  let c := ∏ l ∈ Q with s l = false, x l
  have hc : 0 < c := prod_pos fun l _ => hx l
  have hr (P K : List (I → ℝ)) : (∑ S ∈ Q.powerset, part u v J i j w s P K Q S * ∏ l ∈ S, x l) =
      (-1) ^ K.length * (c * G (rays i j P K)) := by
    have h := sheared_slots (u := u) (v := v) (J := J) (w := w) (s := s) hij hx Q.nodup_toList P K
    rw [toList_toFinset] at h
    rw [show c * G (rays i j P K) = _ from h, ← mul_assoc, ← mul_pow]
    simp
  have hn (P K : List (I → ℝ)) (d : L) :
      G (rays i j P (w d :: K)) = G (ray i j (-1) (w d) :: rays i j P K) :=
    sheared_perm i _ List.perm_middle
  have hm (P K : List (I → ℝ)) (d e : L) : G (rays i j P (w d :: w e :: K)) =
      G (ray i j (-1) (w d) :: ray i j (-1) (w e) :: rays i j P K) :=
    sheared_perm i _ (List.perm_middle.trans (List.perm_middle.cons _))
  have ht (e d : ℝ) (he : |e| ≤ 1) (hd : |d| ≤ 1) :
      G (ray i j e (w a) :: ray i j d (w b) :: rays i j P K) * G (rays i j P K) ≤
        G (ray i j d (w b) :: rays i j P K) * G (ray i j e (w a) :: rays i j P K) := by
    refine sheared_causal (admits_exchange i u v hJ) (ray_causal hij (hw a) he)
      (ray_causal hij (hw b) hd) (fun p hp => ?_) (rays_causal hij hD hM)
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
    exact slot_causal hij hw x l
  have hs (T : Finset L) (P' K' : List (I → ℝ))
      (h : ∀ S ∈ Q.powerset, part u v J i j w s P K univ (S ∪ T) =
        part u v J i j w s P' K' Q S) :
      slice (part u v J i j w s P K univ) Q T x = (-1) ^ K'.length * (c * G (rays i j P' K')) := by
    rw [← hr]
    exact sum_congr rfl fun S hS => by rw [h S hS]
  have mem {S : Finset L} (hS : S ∈ Q.powerset) : a ∉ S ∧ b ∉ S ∧ a ∉ insert b S := by
    have := mem_powerset.mp hS
    refine ⟨fun h => hb' (this h), fun h => hb (this h), fun h => ?_⟩
    rcases mem_insert.mp h with h | h
    · exact hab h
    · exact hb' (this h)
  have u0 (S : Finset L) : S ∪ ∅ = S := union_empty S
  have u1 (S : Finset L) (d : L) : S ∪ {d} = insert d S := union_comm _ _
  have u2 (S : Finset L) : S ∪ {a, b} = insert a (insert b S) := by
    rw [union_comm, insert_union, ← insert_eq]
  change slice _ Q _ x * slice _ Q _ x ≤ slice _ Q _ x * slice _ Q _ x
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  rcases h1 : s a with _ | _ <;> rcases h2 : s b with _ | _
  · rw [hs {a, b} P K fun S hS => by
        rw [u2, ← hQ, part_in_neg ha h1, part_in_neg hb h2],
      hs ∅ P (w a :: w b :: K) fun S hS => by
        rw [u0, ← hQ, part_out_neg (mem hS).1 ha h1, part_out_neg (mem hS).2.1 hb h2,
          Multiset.cons_swap]; rfl,
      hs {a} P (w b :: K) fun S hS => by
        rw [u1, ← hQ, part_in_neg ha h1, part_out_neg (mem hS).2.1 hb h2]; rfl,
      hs {b} P (w a :: K) fun S hS => by
        rw [u1, ← hQ, part_out_neg (mem hS).2.2 ha h1, part_in_neg hb h2]; rfl,
      hm, hn, hn]
    have h := mul_le_mul_of_nonneg_left (ht (-1) (-1) (by simp) (by simp)) hc2.le
    simp only [List.length_cons, pow_succ]
    linear_combination ((-1 : ℝ) ^ K.length) ^ 2 * h
  · rw [hs {a, b} (w b :: P) K fun S hS => by
        rw [u2, ← hQ, part_in_neg ha h1, part_in_pos (mem hS).2.1 hb h2]; rfl,
      hs ∅ P (w a :: K) fun S hS => by
        rw [u0, ← hQ, part_out_neg (mem hS).1 ha h1, part_out_pos (mem hS).2.1 h2]; rfl,
      hs {a} P K fun S hS => by
        rw [u1, ← hQ, part_in_neg ha h1, part_out_pos (mem hS).2.1 h2],
      hs {b} (w b :: P) (w a :: K) fun S hS => by
        rw [u1, ← hQ, part_out_neg (mem hS).2.2 ha h1, part_in_pos (mem hS).2.1 hb h2]; rfl,
      hn, hn]
    have h := mul_le_mul_of_nonneg_left (ht (-1) 1 (by simp) (by simp)) hc2.le
    change c ^ 2 * (G (ray i j (-1) (w a) :: rays i j (w b :: P) K) * _) ≤
      c ^ 2 * (G (rays i j (w b :: P) K) * _) at h
    simp only [List.length_cons, pow_succ]
    linear_combination ((-1 : ℝ) ^ K.length) ^ 2 * h
  · rw [hs {a, b} (w a :: P) K fun S hS => by
        rw [u2, ← hQ, part_in_pos (mem hS).2.2 ha h1, part_in_neg hb h2]; rfl,
      hs ∅ P (w b :: K) fun S hS => by
        rw [u0, ← hQ, part_out_pos (mem hS).1 h1, part_out_neg (mem hS).2.1 hb h2]; rfl,
      hs {a} (w a :: P) (w b :: K) fun S hS => by
        rw [u1, ← hQ, part_in_pos (mem hS).1 ha h1, part_out_neg (mem hS).2.1 hb h2]; rfl,
      hs {b} P K fun S hS => by
        rw [u1, ← hQ, part_out_pos (mem hS).2.2 h1, part_in_neg hb h2],
      hn, hn]
    have h := mul_le_mul_of_nonneg_left (ht 1 (-1) (by simp) (by simp)) hc2.le
    rw [show G (ray i j 1 (w a) :: ray i j (-1) (w b) :: rays i j P K) =
      G (ray i j (-1) (w b) :: rays i j (w a :: P) K) from
        sheared_perm i _ (List.Perm.swap _ _ _)] at h
    change c ^ 2 * _ ≤ c ^ 2 * (_ * G (rays i j (w a :: P) K)) at h
    simp only [List.length_cons, pow_succ]
    linear_combination ((-1 : ℝ) ^ K.length) ^ 2 * h
  · rw [hs {a, b} (w a :: w b :: P) K fun S hS => by
        rw [u2, ← hQ, part_in_pos (mem hS).2.2 ha h1, part_in_pos (mem hS).2.1 hb h2,
          Multiset.cons_swap]; rfl,
      hs ∅ P K fun S hS => by
        rw [u0, ← hQ, part_out_pos (mem hS).1 h1, part_out_pos (mem hS).2.1 h2],
      hs {a} (w a :: P) K fun S hS => by
        rw [u1, ← hQ, part_in_pos (mem hS).1 ha h1, part_out_pos (mem hS).2.1 h2]; rfl,
      hs {b} (w b :: P) K fun S hS => by
        rw [u1, ← hQ, part_out_pos (mem hS).2.2 h1, part_in_pos (mem hS).2.1 hb h2]; rfl]
    have h := mul_le_mul_of_nonneg_left (ht 1 1 (by simp) (by simp)) hc2.le
    change c ^ 2 * (G (rays i j (w a :: w b :: P) K) * _) ≤
      c ^ 2 * (G (rays i j (w b :: P) K) * G (rays i j (w a :: P) K)) at h
    linear_combination ((-1 : ℝ) ^ K.length) ^ 2 * h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable
end
