module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Bell

/-! The pure factors in the exponential. Blocks meeting an exceptional or marked
slot are kept in the other factor for a direct sum over partitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition Tensor Table.Symmetric

variable {V J : Type} [DecidableEq J] {r b : ℕ} {g : ℝ} {w : J → ℝ}

theorem Pure.neg [Fintype V] {A : (Fin b → V) → ℝ} (h : Pure r b A g) :
    Pure r b (-A) g := by
  obtain ⟨M,h₁,h₂,h₃⟩ := h.price
  refine ⟨h.low,h.high,fun π x => congrArg Neg.neg (h.symm π x),
    M,?_,fun hb => ?_,h₃⟩
  · simpa only [square,Pi.neg_apply,neg_sq] using h₁
  · obtain ⟨a,ha⟩ := h₂ hb
    refine ⟨a,fun u v => ?_⟩
    simpa only [Tensor.slot,Pi.neg_apply,neg_mul,sum_neg_distrib,abs_neg] using ha u v

/-- The degree b part on the ordinary slots. -/
def basic (U : Finset J) (b : ℕ) (K : Family J V) : Family J V :=
  fun B x => if B ⊆ U ∧ #B = b then K B x else 0

variable {U : Finset J} {K : Family J V} {W : Finset V} {A : (Fin b → ↥W) → ℝ}

/-- All ordinary blocks of a given degree have the same coefficient table. -/
def Copies (U : Finset J) (K : Family J V) {b : ℕ} (A : (Fin b → ↥W) → ℝ) : Prop :=
  ∀ B : Finset J, B ⊆ U → #B = b → ∀ (x : ↥B → ↥W) (e : Fin b ≃ ↥B),
    K B (fun i => (x i).val) = A (x ∘ e)

theorem Copies.exp_eq (h : Copies U K A) {B : Finset J} (hB : B ⊆ U) (x : ↥B → ↥W) :
    (basic U b K).exp B (fun i => (x i).val) = removal (layerAt b (-A) x) univ := by
  have hm := expo_map (block B) ((basic U b K).at fun i : ↥B => (x i).val) univ
  rw [map_block] at hm
  rw [Family.exp,hm,Table.Symmetric.removal_eq,neg_neg]
  refine expo_congr fun C _ _ => ?_
  have hc : C.map (block B) ⊆ B := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.property
  rw [pull,Family.at_apply _ _ hc,basic,layer,layerAt]
  by_cases he : #C = b
  swap
  · rw [dite_eq_right he,ite_eq_right (by simp [he])]
  have he' : #(C.map (block B)) = b := by rw [card_map,he]
  let e : ↥C ≃ ↥(C.map (block B)) :=
    Equiv.ofBijective (fun i => ⟨block B i.val,mem_map_of_mem _ i.property⟩)
      ⟨fun i j hij => Subtype.ext ((block B).injective (Subtype.mk.inj hij)), fun j => by
        obtain ⟨i,hi,hj⟩ := mem_map.mp j.property
        exact ⟨⟨i,hi⟩,Subtype.ext hj⟩⟩
  rw [ite_eq_left ⟨hc.trans hB,he'⟩,dite_eq_left he]
  exact h _ (hc.trans hB) he' (fun i => x ⟨i,hc i.property⟩)
    ((C.equivFinOfCardEq he).symm.trans e)

theorem Copies.product {S : J → Finset V} (h : Copies U K A) (hp : Pure r b A g)
    (hc : ∀ B : Finset J, #B ≤ 2*r) (hs : ∀ i ∈ U, S i = W)
    (hg : 0 ≤ g) (hw : ∀ i, 0 ≤ w i) (h₁ : ∀ i ∈ U, g ≤ w i) :
    Product S (basic U b K).exp 1 w := by
  classical
  intro B
  rw [one_mul]
  by_cases hB : B ⊆ U
  swap
  · obtain ⟨i,hi,hu⟩ := not_subset.mp hB
    have hz : ∀ x, (basic U b K).exp B x = 0 := by
      refine exp_zero (tag := fun j => j ∉ U) (fun C hC y => ?_) ⟨i,hi,hu⟩
      obtain ⟨j,hj,hn⟩ := hC
      exact ite_eq_right (fun h' => hn (h'.1 hj))
    rw [amount_zero hz]
    exact prod_nonneg fun i _ => hw _
  have e : (fun i : ↥B => S i) = fun _ => W := funext fun i => hs _ (hB i.property)
  rw [amount,e,rect_const]
  simp_rw [h.exp_eq hB]
  refine (hp.neg.removal_bound (ι := ↥B) hg (by simpa using hc B)).trans ?_
  rw [Fintype.card_coe,← prod_const]
  exact prod_le_prod₀ (fun _ _ => hg) fun i hi => h₁ i (hB hi)

/-- Terms not covered by the pure factors up to order b. -/
def leftover (U : Finset J) (b : ℕ) (K : Family J V) : Family J V :=
  fun B x => if B ⊆ U ∧ #B ≤ b then 0 else K B x

theorem leftover.product {S : J → Finset V} (hr : 1 ≤ r) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ B : Finset J, #B ≤ 2*r)
    (h : ∀ B : Finset J, B.Nonempty → ¬ (B ⊆ U ∧ #B ≤ b) →
      amount S K B ≤ ∏ i ∈ B, w i / (2*r)) :
    Product S (leftover U b K).exp 1 w := by
  have h₂ : (0:ℝ) < 2*r := mul_pos (by norm_num) (Nat.cast_pos.mpr hr)
  refine product_exp h₂ hw (fun B => by exact_mod_cast hc B) fun B hB => ?_
  by_cases hh : B ⊆ U ∧ #B ≤ b
  · rw [amount_zero (fun _ => ite_eq_left hh)]
    exact prod_nonneg fun i _ => div_nonneg (hw i) h₂.le
  · have e : leftover U b K B = K B := funext fun _ => ite_eq_right hh
    unfold amount
    rw [e]
    exact h B hB hh

theorem exp_split_two (U : Finset J) (K : Family J V) :
    K.exp = (basic U 1 K).exp.mul ((basic U 2 K).exp.mul (leftover U 2 K).exp) := by
  rw [← Family.exp_add,← Family.exp_add]
  refine Family.exp_congr fun A hA => ?_
  have ha := card_pos.mpr hA
  ext x
  simp only [Family.add,basic,leftover]
  by_cases h : A ⊆ U
  · rcases (by omega : #A = 1 ∨ #A = 2 ∨ 2 < #A) with he | he | he
    · simp [h,he]
    · simp [h,he]
    · simp [h,he.not_ge,show #A ≠ 1 by omega,show #A ≠ 2 by omega]
  · simp [h]

theorem exp_split_three (U : Finset J) (K : Family J V) :
    K.exp = (basic U 1 K).exp.mul ((basic U 2 K).exp.mul
      ((basic U 3 K).exp.mul (leftover U 3 K).exp)) := by
  rw [← Family.exp_add,← Family.exp_add,← Family.exp_add]
  refine Family.exp_congr fun A hA => ?_
  have ha := card_pos.mpr hA
  ext x
  simp only [Family.add,basic,leftover]
  by_cases h : A ⊆ U
  · rcases (by omega : #A = 1 ∨ #A = 2 ∨ #A = 3 ∨ 3 < #A) with he | he | he | he
    · simp [h,he]
    · simp [h,he]
    · simp [h,he]
    · simp [h,he.not_ge,show #A ≠ 1 by omega,show #A ≠ 2 by omega,show #A ≠ 3 by omega]
  · simp [h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
