module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Product
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Posterior

/-! A rectangular Gram estimate in terms of the costs of the mixed cumulants and
the square sums of the remaining positions. It works for all Schatten exponents at least two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition Table.Partition.Series

variable {J V Ω : Type} [DecidableEq J] [Fintype J] [DecidableEq V]
  {d n H : ℝ} {p : ℕ → Prop} [DecidablePred p]

omit [DecidableEq J] [Fintype J] in
theorem crossing {g : J → Bool} {A : Finset J} (h : ¬ Within g A) :
    2 ≤ #A ∧ (∃ a : ↥A, g a.val = true) ∧ (∃ a : ↥A, ¬g a.val = true) := by
  have hs : (∃ a : ↥A, g a.val = true) ∧ (∃ a : ↥A, ¬g a.val = true) := by
    unfold Within at h
    push Not at h
    obtain ⟨i,hi,l,hl,hil⟩ := h
    cases h₁ : g i <;> cases h₂ : g l
    · exact absurd (h₁.trans h₂.symm) hil
    · exact ⟨⟨⟨l,hl⟩,h₂⟩,⟨⟨i,hi⟩,by simp [h₁]⟩⟩
    · exact ⟨⟨⟨i,hi⟩,h₁⟩,⟨⟨l,hl⟩,by simp [h₂]⟩⟩
    · exact absurd (h₁.trans h₂.symm) hil
  refine ⟨?_,hs⟩
  obtain ⟨⟨i,hi⟩,l,hl⟩ := hs
  rw [← Fintype.card_coe]
  exact Fintype.one_lt_card_iff.mpr ⟨i,l,fun e => hl (e ▸ hi)⟩

omit [Fintype J] in
theorem expo_price {g : J → Bool} {A : Finset J} (p : ℕ → Prop) [DecidablePred p]
    {w : J → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : 0 < n) (hc : (#A:ℝ) ≤ n) :
    let z := expo (cross g (level p fun B => ∏ i ∈ B, w i / n)) A
    0 ≤ z ∧ z ≤ ∏ i ∈ A, w i := by
  have hh (B : Finset J) : 0 ≤ ∏ i ∈ B, w i / n :=
    prod_nonneg fun i _ => div_nonneg (hw i) hn.le
  constructor
  · refine expo_nonneg fun B _ _ => ?_
    unfold cross level cut
    split_ifs <;> first | exact hh B | exact le_rfl
  · refine (expo_le (w := fun i => w i / n) (fun B _ _ => ?_)).trans ?_
    swap
    · rw [prod_div_distrib,prod_const,← mul_div_assoc,div_le_iff₀ (by positivity),
        mul_comm _ (n^_)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _)
        (prod_nonneg fun i _ => hw i)
    · unfold cross level cut
      split_ifs <;> exact ⟨by first | exact hh B | exact le_rfl,by first | exact le_rfl | exact hh B⟩

theorem sum_compl {f g : Finset J → ℝ} {w : J → ℝ}
    (hf : ∀ A, 0 ≤ f A ∧ f A ≤ H * ∏ i ∈ A, w i)
    (hg : ∀ A, 0 ≤ g A ∧ g A ≤ ∏ i ∈ A, w i) :
    ∑ A : Finset J, f A * g Aᶜ ≤ 2^Fintype.card J * H * ∏ i, w i := by
  have h (A) : f A * g Aᶜ ≤ H * ∏ i, w i := by
    refine (mul_le_mul (hf A).2 (hg Aᶜ).2 (hg Aᶜ).1 ((hf A).1.trans (hf A).2)).trans_eq ?_
    rw [mul_assoc,prod_mul_prod_compl]
  refine (sum_le_sum fun A _ => h A).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_finset,nsmul_eq_mul]
  push_cast
  ring

variable {D : Finset V} {X : J ⊕ J → Finset V} {w : J ⊕ J → ℝ}
  {Q : V → Ω → ℝ} {E F : (Ω → ℝ) → ℝ}

/-- The masked two-column bound, reserving one inverse power per mixed slot
to pay for partitions. -/
theorem gram_pair (hd : 2 ≤ d) (p : ℕ → Prop) [DecidablePred p]
    (hF : LinearOn F Q) (hX : ∀ i, X i ⊆ D) (hw : ∀ i, 0 ≤ w i)
    (hn : 0 < n) (hc : (Fintype.card (J ⊕ J):ℝ) ≤ n)
    (hm : ∀ A : Finset (J ⊕ J), rect (fun a : ↥A => X a.val)
      (fun x => F (removed p E Q x)) ≤ H * ∏ i ∈ A, w i)
    (hk : ∀ A : Finset (J ⊕ J), ¬ Within Sum.isLeft A → p #A →
      Cross d (bend (fun a : ↥A => a.val.isLeft = true)
        (clip D (fun a : ↥A => X a.val) (Tensor.joint E Q))) (∏ i ∈ A, w i / n)) :
    Cross d (bend (fun a => a.isLeft = true) (clip D X (pairMean p E Q F)))
      (2^Fintype.card (J ⊕ J) * H * ∏ i, w i) := by
  let M := fun i => diag (pick D (X i))
  let U := fun x : ↥D => Q x.val
  let c := fun A : Finset (J ⊕ J) => ∏ i ∈ A, w i / n
  have hk' (A : Finset (J ⊕ J)) (ha : ¬Within Sum.isLeft A) (hb : p #A) :
      Cross d (bend (fun a : ↥A => a.val.isLeft = true)
        (act (fun i : ↥A => M i) (Tensor.joint E U))) (c A) := by
    specialize hk A ha hb
    rw [clip_act] at hk
    exact hk
  rw [clip_act]
  intro _
  refine ((isCross hd).gram_act (I := J) (I' := J) p E U (E' := F)
    (fun x => hF _ (fun i => (x i).val)) M (c := c) hk').trans ?_
  refine sum_compl (fun A => ⟨size_nonneg _,?_⟩) fun A =>
    expo_price p hw hn ((Nat.cast_le.mpr (card_le_univ A)).trans hc)
  specialize hm A
  rw [← clip_size (D := D) (fun a : ↥A => hX a.val),clip_act] at hm
  exact hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
