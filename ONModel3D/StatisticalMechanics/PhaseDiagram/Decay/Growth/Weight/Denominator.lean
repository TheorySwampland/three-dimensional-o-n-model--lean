module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Dipole

/-! The lower bound in large-charge/tensorhardy.md (10). The next dipole is exchanged with
the whole family of the previous ones, so that no division by a mean is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight

open Leg

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
  {F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ}
  {A D B : I → ℝ} {w : O → ℝ} {n c : ℕ} {K L : ℝ} {s : Finset (I ⊕ O)}

/-- The size of `L` for the lower bound of at most `c` dipoles. -/
def need (c : ℕ) (K : ℝ) : ℝ := (2*K)^c * (c * base c K)

omit [DecidableEq I] [DecidableEq O] in
private theorem card_map (f : I → Leg I O) (S : Finset I) : (S.val.map f).card = S.card :=
  Multiset.card_map _ _

private theorem dipole_eq (h : Weighted F A D B w n K L) (σ : I → Bool) (i : I) :
    F {posi σ i} {nega σ i} = A i := by
  cases hσ : σ i
  · simp only [posi,nega,hσ,Bool.cond_false]
    rw [h.flip,h.dipole]
  · simp only [posi,nega,hσ,Bool.cond_true]
    exact h.dipole i

/-- A term of the exchange which breaks the dipoles at `i` and `j`. -/
theorem broken_le (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K) (σ : I → Bool)
    (S : Finset I) {i j : I} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    (hS : ∀ k ∈ S, .inl k ∈ s) (hsi : .inl i ∈ s) (hsj : .inl j ∈ s) (hn : 2*(S.card+1) ≤ n) :
    L * (F {posi σ j} {nega σ i} *
      F (posi σ i::ₘS.val.map (posi σ)) (nega σ j::ₘS.val.map (nega σ))) ≤
      base (S.card+1) K * (A i * (A j * ∏ k ∈ S, A k)) := by
  obtain ⟨ht,hf⟩ := table_dipole (O := O) σ S hij hi hj
  have h₁ := h.cross (posi σ j) (nega σ i) (by simpa using hij.symm)
  have hp (k : I) : price D w (posi σ k) = D k := by cases hσ : σ k <;> simp [posi,price,hσ]
  have hq (k : I) : price D w (nega σ k) = D k := by cases hσ : σ k <;> simp [nega,price,hσ]
  rw [hp,hq] at h₁
  have h₂ := plain (s := s) h hL hK _ _ ht (fun y hy => by
      simp only [Multiset.mem_add,Multiset.mem_cons,Multiset.mem_map] at hy
      rcases hy with (rfl | ⟨k,hk,rfl⟩) | (rfl | ⟨k,hk,rfl⟩)
      · simpa using hsi
      · simpa using hS k hk
      · simpa using hsj
      · simpa using hS k hk) hf
    (by simp only [Multiset.card_add,Multiset.card_cons,card_map]; omega)
  rw [weight_broken σ S hij hi hj hsi hsj,weight_dipole (fun k => (h.pos k).1.le) σ S hS,
    Multiset.card_cons,card_map] at h₂
  have hZ : 0 ≤ ∏ k ∈ S, A k := Finset.prod_nonneg fun k _ => (h.pos k).1.le
  have hb := (base_pos hK (S.card+1)).le
  have hDi := (h.pos i).2.1
  have hDj := (h.pos j).2.1
  have h₃ : D j^2 ≤ A j := (le_mul_of_one_le_left (sq_nonneg _) hL).trans (h.small j)
  have hAi := (h.pos i).1
  calc _ ≤ L * ((D j * D i) * (base (S.card+1) K * (D i * D j * ∏ k ∈ S, A k))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (h.nonneg _ _) (by positivity))
          (by linarith)
    _ = base (S.card+1) K * (∏ k ∈ S, A k) * ((L * D i^2) * D j^2) := by ring
    _ ≤ base (S.card+1) K * (∏ k ∈ S, A k) * (A i * A j) := by
        have := h.small i
        gcongr
    _ = _ := by ring

/-- The lower bound for a family of dipoles, with explicit constants. -/
theorem denominator (h : Weighted F A D B w n K L) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hN : need c K ≤ L) (hc : 4*c ≤ n) (σ : I → Bool) (S : Finset I)
    (hS : ∀ i ∈ S, .inl i ∈ s) (hSc : S.card ≤ c) :
    ∏ i ∈ S, A i ≤ (2*K)^S.card * F (S.val.map (posi σ)) (S.val.map (nega σ)) := by
  induction S using Finset.induction_on with
  | empty => simp [h.empty]
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hSc ⊢
    have hS' : ∀ k ∈ S, .inl k ∈ s := fun k hk => hS k (Finset.mem_insert_of_mem hk)
    have hsi := hS i (Finset.mem_insert_self _ _)
    have ih := ih hS' (by omega)
    rw [Finset.prod_insert hi,Finset.insert_val_of_notMem hi,Multiset.map_cons,Multiset.map_cons]
    have he := h.exchange 0 0 (posi σ i::ₘ0) (nega σ i::ₘ0) (S.val.map (posi σ))
      (S.val.map (nega σ)) (by
        simp only [Multiset.card_add,Multiset.card_cons,Multiset.card_zero,card_map]
        omega) (fun o ho => by
        simp only [zero_add,Multiset.mem_add,Multiset.mem_map] at ho
        rcases ho with ⟨k,-,hk⟩ | ⟨k,-,hk⟩ <;> cases hσ : σ k <;> simp [posi,nega,hσ] at hk)
      (posi σ i) (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
      Multiset.erase_cons_head,zero_add,add_zero,h.empty,one_mul] at he
    simp only [Multiset.cons_zero] at he
    rw [dipole_eq h] at he
    have hW : 0 ≤ ∏ k ∈ S, A k := Finset.prod_nonneg fun k _ => (h.pos k).1.le
    have hAi := (h.pos i).1
    have hLp : 0 < L := by linarith
    have hb := base_pos hK c
    have hs := sum_le (S.val.map (posi σ)) (fun y => F {y} {nega σ i} *
        F (posi σ i::ₘ(S.val.map (posi σ)).erase y) (S.val.map (nega σ)))
      (c := base c K * (A i * ∏ k ∈ S, A k) / L) (fun y hy => by
        obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hy
        have hj : j ∈ S := hj
        obtain ⟨R,hR,rfl⟩ : ∃ R, j ∉ R ∧ insert j R = S :=
          ⟨S.erase j,Finset.notMem_erase _ _,Finset.insert_erase hj⟩
        rw [Finset.card_insert_of_notMem hR] at hSc
        rw [Finset.insert_val_of_notMem hR,Multiset.map_cons,Multiset.map_cons,
          Multiset.erase_cons_head,Finset.prod_insert hR,le_div_iff₀' hLp]
        have hA : 0 ≤ ∏ k ∈ R, A k := Finset.prod_nonneg fun k _ => (h.pos k).1.le
        have hAj := (h.pos j).1
        refine (broken_le (s := s) h hL hK σ R
          (by rintro rfl; exact hi hj) (fun hk => hi (Finset.mem_insert_of_mem hk)) hR
          (fun k hk => hS' k (Finset.mem_insert_of_mem hk)) hsi (hS' j hj) (by omega)).trans
          (mul_le_mul_of_nonneg_right (base_mono hK (by omega)) (by positivity)))
    rw [card_map] at hs
    have hn : (2*K)^(S.card+1) * (S.card * base c K) ≤ L := by
      refine le_trans ?_ hN
      have : (S.card:ℝ) ≤ c := by exact_mod_cast (by omega : S.card ≤ c)
      have : 1 ≤ 2*K := by linarith
      unfold need
      gcongr
    have hF := h.nonneg (posi σ i::ₘS.val.map (posi σ)) (nega σ i::ₘS.val.map (nega σ))
    set Z := F (posi σ i::ₘS.val.map (posi σ)) (nega σ i::ₘS.val.map (nega σ))
    set V := A i * ∏ k ∈ S, A k
    have hV : 0 ≤ V := by positivity
    have h₁ : V ≤ (2*K)^S.card * (K * (Z + S.card * (base c K * V / L))) := by
      calc V ≤ A i * ((2*K)^S.card * F (S.val.map (posi σ)) (S.val.map (nega σ))) :=
            mul_le_mul_of_nonneg_left ih hAi.le
        _ = (2*K)^S.card * (A i * F (S.val.map (posi σ)) (S.val.map (nega σ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl hs) (by linarith))) (by positivity)
    have h₂ : (2*K)^(S.card+1) * (S.card * base c K) * V / L ≤ V := by
      rw [div_le_iff₀ hLp,mul_comm V L]
      exact mul_le_mul_of_nonneg_right hn hV
    have h₃ : 2 * ((2*K)^S.card * (K * (Z + S.card * (base c K * V / L)))) =
        (2*K)^(S.card+1) * Z + (2*K)^(S.card+1) * (S.card * base c K) * V / L := by ring
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight
end
