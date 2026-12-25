module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Table

/-! The possible exchanges in large-charge/tensorhardy.md, 从标签交换到逐腿权. The first
table contains a positive double label at `i` and negative ones exactly at the centres
in `J`. One leg of each of them is common to the auxiliary table and is written apart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight

open Leg

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
  {A D B : I → ℝ} {w : O → ℝ} {s : Finset (I ⊕ O)}
  {T U T' U' P' Q' : Multiset (Leg I O)} {i j : I} {J : Finset I}

structure Stage (i : I) (J : Finset I) (T U : Multiset (Leg I O)) : Prop where
  table : Table (fix i::ₘfix i::ₘT) (J.val.map fix+U)
  twice : ∀ k, k ∈ J ↔ (J.val.map fix+U).count (fix k) = 2

/-- The four tables after an exchange. The leg `fix i` moves to the auxiliary table. A
leg `y` of the first table goes with it, or the auxiliary leg at `j ∈ J` comes back. -/
inductive Move (i : I) (J : Finset I) (T U : Multiset (Leg I O)) :
    Multiset (Leg I O) → Multiset (Leg I O) → Multiset (Leg I O) → Multiset (Leg I O) → Prop
  | take (y : Leg I O) (hy : y ∈ U) : Move i J T U (fix i::ₘT) (J.val.map fix+U.erase y)
      (fix i::ₘfix i::ₘJ.val.map aux) (J.val.map fix+y::ₘ{aux i})
  | back (j : I) (hj : j ∈ J) : Move i J T U (fix i::ₘaux j::ₘT) (J.val.map fix+U)
      (fix i::ₘfix i::ₘ(J.val.map aux).erase (aux j)) (J.val.map fix+{aux i})

theorem count_fix (J : Finset I) (k : I) :
    (J.val.map (fix (O := O))).count (fix k) = (if k ∈ J then 1 else 0) ∧
    (J.val.map (fix (O := O))).count (aux k) = 0 ∧
    (J.val.map (aux (O := O))).count (aux k) = (if k ∈ J then 1 else 0) ∧
    (J.val.map (aux (O := O))).count (fix k) = 0 := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    rw [Finset.insert_val_of_notMem ha]
    simp only [Multiset.map_cons,Multiset.count_cons,h₁,h₂,h₃,h₄]
    by_cases hk : k = a
    · subst hk
      simp [ha]
    · simp [hk]

theorem count_fix_free (J : Finset I) (o : O) :
    (J.val.map fix).count (free o) = 0 ∧ (J.val.map aux).count (free o) = 0 := by
  constructor <;> exact Multiset.count_eq_zero.mpr (by simp)

/-- The labels at a centre. It is `i`, belongs to `J` or carries no negative double label. -/
theorem Stage.local (h : Stage i J T U) (k : I) :
    (k = i ∧ k ∉ J ∧ T.count (fix k) = 0 ∧ U.count (fix k) = 0 ∧ T.count (aux k) = 0) ∨
    (k ≠ i ∧ k ∈ J ∧ T.count (fix k) = 0 ∧ U.count (fix k) = 1 ∧ U.count (aux k) = 0) ∨
    (k ≠ i ∧ k ∉ J ∧ T.count (fix k)+U.count (fix k) ≤ 2 ∧ U.count (fix k) ≤ 1 ∧
      (U.count (fix k) = 0 ∧ T.count (aux k) = 0 ∨ T.count (fix k) = 0 ∧ U.count (aux k) = 0)) := by
  have h₁ := h.table.sign k
  have h₂ := h.table.few k
  have h₃ := h.twice k
  obtain ⟨c₁,c₂,-,-⟩ := count_fix (O := O) J k
  simp only [Multiset.count_add,Multiset.count_cons,c₁,c₂,fix.injEq,reduceCtorEq,
    ite_false] at h₁ h₂ h₃
  rcases eq_or_ne k i with rfl | hk
  · simp only [ite_true] at h₁ h₂
    have hj : k ∉ J := fun hj => by
      have := h₃.mp hj
      omega
    exact .inl ⟨rfl,hj,by omega,by omega,by omega⟩
  by_cases hj : k ∈ J
  · have h₄ := h₃.mp hj
    simp only [hj,hk,ite_true,ite_false] at h₁ h₂ h₄
    exact .inr (.inl ⟨hk,hj,by omega,by omega,by omega⟩)
  · have h₄ := mt h₃.mpr hj
    simp only [hj,hk,ite_false] at h₁ h₂ h₄
    exact .inr (.inr ⟨hk,hj,by omega,by omega,by omega⟩)

local macro "choose_shift" : tactic => `(tactic| first
  | exact .keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | exact .hold (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | exact .move (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | exact .both (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | exact .back (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | exact .lone (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | exact .away (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Every exchange is one of the seven changes at each centre. -/
theorem Move.shift (h : Stage i J T U) (m : Move i J T U T' U' P' Q') (k : I) :
    Shift ((fix i::ₘfix i::ₘT+(J.val.map fix+U)).count (fix k))
      ((fix i::ₘfix i::ₘT+(J.val.map fix+U)).count (aux k))
      ((T'+U').count (fix k)) ((T'+U').count (aux k))
      ((P'+Q').count (fix k)) ((P'+Q').count (aux k))
      ((fix (O := O) i::ₘJ.val.map aux+(J.val.map fix+{aux i})).count (fix k))
      ((fix (O := O) i::ₘJ.val.map aux+(J.val.map fix+{aux i})).count (aux k)) := by
  have hl := h.local k
  obtain ⟨c₁,c₂,c₃,c₄⟩ := count_fix (O := O) J k
  cases m with
  | take y hy =>
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.erase_cons_head]
    cases y with
    | fix j =>
      simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,c₁,c₂,c₃,c₄,
        fix.injEq,aux.injEq,reduceCtorEq,ite_false] at hl ⊢
      rcases hl with ⟨rfl,hj,hl⟩ | ⟨hk,hj,hl⟩ | ⟨hk,hj,hl⟩ <;> rcases eq_or_ne k j with rfl | he <;>
        simp only [*,ite_true,ite_false] at hl ⊢ <;> choose_shift
    | aux j =>
      simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,c₁,c₂,c₃,c₄,
        fix.injEq,aux.injEq,reduceCtorEq,ite_false] at hl ⊢
      rcases hl with ⟨rfl,hj,hl⟩ | ⟨hk,hj,hl⟩ | ⟨hk,hj,hl⟩ <;> rcases eq_or_ne k j with rfl | he <;>
        simp only [*,ite_true,ite_false] at hl ⊢ <;> choose_shift
    | free o =>
      simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,c₁,c₂,c₃,c₄,
        fix.injEq,aux.injEq,reduceCtorEq,ite_false] at hl ⊢
      rcases hl with ⟨rfl,hj,hl⟩ | ⟨hk,hj,hl⟩ | ⟨hk,hj,hl⟩ <;>
        simp only [*,ite_true,ite_false] at hl ⊢ <;> choose_shift
  | back j hm =>
    simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,count_erase,c₁,c₂,
      c₃,c₄,fix.injEq,aux.injEq,reduceCtorEq,ite_false] at hl ⊢
    rcases hl with ⟨rfl,hj,hl⟩ | ⟨hk,hj,hl⟩ | ⟨hk,hj,hl⟩ <;> rcases eq_or_ne k j with rfl | he <;>
      first
      | exact absurd hm hj
      | simp only [*,ite_true,ite_false] at hl ⊢; choose_shift

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight
end
