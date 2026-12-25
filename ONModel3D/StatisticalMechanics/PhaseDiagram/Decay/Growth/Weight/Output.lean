module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Move

/-! The two tables after an exchange in large-charge/tensorhardy.md are again tables of the
recursion. The first one has fewer fixed legs, and neither one is much longer than before. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight

open Leg

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
  {s : Finset (I ⊕ O)}
  {T U T' U' P' Q' : Multiset (Leg I O)} {i j : I} {J : Finset I}

def fixed : Leg I O → Bool
  | .fix _ => true
  | .aux _ => false
  | .free _ => false

omit [DecidableEq I] [DecidableEq O] in
theorem fixed_fix (i : I) : fixed (O := O) (fix i) = true := rfl

omit [DecidableEq I] [DecidableEq O] in
theorem fixed_aux (i : I) : fixed (O := O) (aux i) = false := rfl

local macro "settle" : tactic => `(tactic| first | omega | (simp; done) | (simp; omega) |
  (split_ifs at * <;> simp_all; done))

theorem Move.first (h : Stage i J T U) (m : Move i J T U T' U' P' Q') : Table T' U' := by
  constructor
  · intro k
    have hl := h.local k
    obtain ⟨c₁,c₂,-,-⟩ := count_fix (O := O) J k
    cases m with
    | take y hy =>
      simp only [Multiset.count_add,Multiset.count_cons,count_erase,c₁,c₂,fix.injEq,
        reduceCtorEq,ite_false]
      rcases hl with ⟨rfl,hj,hl⟩ | ⟨hk,hj,hl⟩ | ⟨hk,hj,hl⟩ <;>
        simp only [*,ite_true,ite_false] <;> settle
    | back j hm =>
      simp only [Multiset.count_add,Multiset.count_cons,c₁,c₂,fix.injEq,aux.injEq,
        reduceCtorEq,ite_false]
      rcases hl with ⟨rfl,hj,hl⟩ | ⟨hk,hj,hl⟩ | ⟨hk,hj,hl⟩ <;>
        rcases eq_or_ne k j with rfl | he <;>
        first
        | exact absurd hm hj
        | simp only [*,ite_true,ite_false]; settle
  · intro k
    have hl := h.table.few k
    cases m with
    | take y hy =>
      simp only [Multiset.count_add,Multiset.count_cons,count_erase] at hl ⊢
      omega
    | back j hm =>
      simp only [Multiset.count_add,Multiset.count_cons,reduceCtorEq,ite_false] at hl ⊢
      omega
  · intro o
    have hl := h.table.free o
    cases m with
    | take y hy =>
      simp only [Multiset.count_add,Multiset.count_cons,count_erase,reduceCtorEq,
        ite_false] at hl ⊢
      omega
    | back j hm =>
      simpa only [Multiset.count_add,Multiset.count_cons,reduceCtorEq,ite_false] using hl

theorem Move.second (h : Stage i J T U) (m : Move i J T U T' U' P' Q') : Table P' Q' := by
  constructor
  · intro k
    have hl := h.local k
    obtain ⟨c₁,c₂,c₃,c₄⟩ := count_fix (O := O) J k
    cases m with
    | take y hy =>
      obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hy
      simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,c₁,c₂,c₃,c₄,
        fix.injEq,aux.injEq,reduceCtorEq,ite_false] at hl ⊢
      rcases hl with ⟨rfl,hj,hl⟩ | ⟨hk,hj,hl⟩ | ⟨hk,hj,hl⟩ <;>
        simp only [*,ite_true,ite_false] at hl ⊢ <;> cases y <;>
        simp only [fix.injEq,aux.injEq,reduceCtorEq,ite_false] at hl ⊢ <;> settle
    | back j hm =>
      simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,count_erase,
        c₁,c₂,c₃,c₄,fix.injEq,aux.injEq,reduceCtorEq,ite_false]
      rcases hl with ⟨rfl,hj,hl⟩ | ⟨hk,hj,hl⟩ | ⟨hk,hj,hl⟩ <;>
        simp only [*,ite_true,ite_false] <;> settle
  · intro k
    have hl := h.local k
    obtain ⟨c₁,c₂,c₃,c₄⟩ := count_fix (O := O) J k
    cases m with
    | take y hy =>
      obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hy
      simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,c₁,c₄,
        fix.injEq,reduceCtorEq,ite_false] at hl ⊢
      rcases hl with ⟨rfl,hj,hl⟩ | ⟨hk,hj,hl⟩ | ⟨hk,hj,hl⟩ <;>
        simp only [*,ite_true,ite_false] at hl ⊢ <;> settle
    | back j hm =>
      simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,count_erase,
        c₁,c₄,fix.injEq,reduceCtorEq,ite_false]
      rcases hl with ⟨rfl,hj,hl⟩ | ⟨hk,hj,hl⟩ | ⟨hk,hj,hl⟩ <;>
        simp only [*,ite_true,ite_false] <;> settle
  · intro o
    left
    cases m with
    | take y hy => simp
    | back j hj => simp

theorem Move.count_first (m : Move i J T U T' U' P' Q') (k : I) :
    T'.count (fix k) + U'.count (fix k) + (if k = i then 1 else 0) ≤
      (fix i::ₘfix i::ₘT).count (fix k) + (J.val.map fix+U).count (fix k) := by
  cases m with
  | take y hy =>
    have := Multiset.count_le_of_le (fix k) (Multiset.erase_le y U)
    simp only [Multiset.count_add,Multiset.count_cons,fix.injEq]
    omega
  | back j hj =>
    simp only [Multiset.count_add,Multiset.count_cons,fix.injEq,reduceCtorEq,ite_false]
    omega

theorem Move.count_second (m : Move i J T U T' U' P' Q') {k : I} (hk : k ≠ i) :
    P'.count (fix k) = 0 := by
  cases m with
  | take y hy => simp [hk]
  | back j hj => simp [hk]

theorem Move.free (m : Move i J T U T' U' P' Q') (o : O) :
    (T'+U').count (free o) + (P'+Q').count (free o) =
      (fix i::ₘfix i::ₘT+(J.val.map fix+U)).count (free o) +
      (fix i::ₘJ.val.map aux+(J.val.map fix+{aux i})).count (free o) := by
  cases m with
  | take y hy =>
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hy
    simp only [Multiset.erase_cons_head,Multiset.count_add,Multiset.count_cons,reduceCtorEq,
      ite_false]
    omega
  | back j hj =>
    simp only [Multiset.count_add,Multiset.count_cons,count_erase,reduceCtorEq,ite_false]
    omega

theorem Move.within (hs : Within s (fix i::ₘfix i::ₘT+(J.val.map fix+U)))
    (m : Move i J T U T' U' P' Q') : Within s (T'+U') ∧ Within s (P'+Q') := by
  have hi : .inl i ∈ s := hs (fix i) (by simp)
  have hJ (k) (hk : k ∈ J) : .inl k ∈ s := hs (fix k) (by simp [hk])
  have hT (y) (hy : y ∈ T) : centre y ∈ s := hs y (by simp [hy])
  have hU (y) (hy : y ∈ U) : centre y ∈ s := hs y (by simp [hy])
  have hF (y) (hy : y ∈ J.val.map fix) : centre y ∈ s := hs y (by
    simp only [Multiset.mem_add]; exact .inr (.inl hy))
  have hX (y : Leg I O) (hy : y ∈ J.val.map aux) : centre y ∈ s := by
    obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp hy
    exact hJ k hk
  cases m with
  | take y hy =>
    constructor <;> intro z hz <;>
      simp only [Multiset.mem_add,Multiset.mem_cons,Multiset.mem_singleton] at hz
    · rcases hz with (rfl | hz) | (hz | hz)
      exacts [hi,hT z hz,hF z hz,hU z (Multiset.mem_of_mem_erase hz)]
    · rcases hz with (rfl | rfl | hz) | (hz | rfl | rfl)
      exacts [hi,hi,hX z hz,hF z hz,hU _ hy,hi]
  | back j hj =>
    constructor <;> intro z hz <;>
      simp only [Multiset.mem_add,Multiset.mem_cons,Multiset.mem_singleton] at hz
    · rcases hz with (rfl | rfl | hz) | (hz | hz)
      exacts [hi,hJ j hj,hT z hz,hF z hz,hU z hz]
    · rcases hz with (rfl | rfl | hz) | (hz | rfl)
      exacts [hi,hi,hX z (Multiset.mem_of_mem_erase hz),hF z hz,hi]

theorem Stage.card_le (h : Stage i J T U) : J.card ≤ U.card := by
  have hle : J.val.map fix ≤ U := Multiset.le_iff_count.mpr fun a => by
    cases a with
    | fix k =>
      obtain ⟨c₁,-,-,-⟩ := count_fix (O := O) J k
      rw [c₁]
      rcases h.local k with ⟨-,hj,-⟩ | ⟨-,hj,hl⟩ | ⟨-,hj,-⟩ <;> simp only [hj,ite_true,ite_false] <;>
        omega
    | aux k => rw [(count_fix J k).2.1]; exact Nat.zero_le _
    | free o => rw [(count_fix_free J o).1]; exact Nat.zero_le _
  simpa using Multiset.card_le_card hle

theorem Move.card (h : Stage i J T U) (m : Move i J T U T' U' P' Q') :
    (T'+U').card ≤ (fix i::ₘfix i::ₘT+(J.val.map fix+U)).card ∧
    (P'+Q').card ≤ (fix i::ₘfix i::ₘT+(J.val.map fix+U)).card+2 := by
  have := h.card_le
  cases m with
  | take y hy =>
    have := Multiset.card_le_card (Multiset.erase_le y U)
    simp only [Multiset.card_add,Multiset.card_cons,Multiset.card_map,Multiset.card_singleton,
      Finset.card_val]
    omega
  | back j hj =>
    have := Multiset.card_le_card (Multiset.erase_le (aux (O := O) j) (J.val.map aux))
    simp only [Multiset.card_add,Multiset.card_cons,Multiset.card_map,Multiset.card_singleton,
      Finset.card_val] at this ⊢
    omega

theorem Move.fixed (m : Move i J T U T' U' P' Q') :
    (T'+U').countP (fun a => fixed a = true) <
      (fix i::ₘfix i::ₘT+(J.val.map fix+U)).countP (fun a => fixed a = true) := by
  cases m with
  | take y hy =>
    have := Multiset.countP_le_of_le (fun a => fixed a = true) (Multiset.erase_le y U)
    simp only [Multiset.countP_add,Multiset.countP_cons,fixed_fix,ite_true]
    omega
  | back j hj =>
    simp only [Multiset.countP_add,Multiset.countP_cons,fixed_fix,fixed_aux,ite_true,Bool.false_eq_true,
      ite_false]
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight
end
