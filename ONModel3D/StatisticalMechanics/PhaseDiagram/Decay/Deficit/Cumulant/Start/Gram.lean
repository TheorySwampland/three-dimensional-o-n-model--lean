module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Shift

/-! The second moments of the tables corrected to the third order, in the fourth Schatten norm,
from small cumulants of the same state, slow/start.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start

open Finset
open Table.Partition Table.Partition.Series
open Tensor (joint)

variable {Ω V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {E : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {χ : V → ℝ} {t θ : ℝ} {m k : ℕ}

/-- The means of the corrected tables. -/
theorem Small.third_mean (h : Small E Q χ t θ m k) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hE : LinearOn E Q)
    (h1 : E (fun _ => 1) = 1) (mark : J → Bool) (S : Finset J) (hS : #S ≤ m)
    (hk : marks mark ≤ k) :
    size (act (fun i : {i // i ∈ S} => slots χ mark i)
      fun x : {i // i ∈ S} → V => E (removed (fun n => n ≤ 3) E Q x)) ≤
        (#S : ℝ) ^ #S * ∏ i ∈ S, fac t θ mark i := by
  have e := congrArg (fun K : Family J V => (K.act (slots χ mark)).mass S)
    (meanTable_self (J := J) (fun n => n ≤ 3) E Q hE h1)
  have h2 : ((meanTable (fun n => n ≤ 3) E E Q : Family J V).act (slots χ mark)).mass S ≤
      expo ((kept (fun n => ¬ n ≤ 3) E Q : Family J V).act (slots χ mark)).mass S := by
    refine (le_of_eq e).trans ?_
    rw [Family.act_exp]
    exact Family.mass_exp _ S
  refine h2.trans (expo_le fun A hA _ => ⟨Family.mass_nonneg _ A, ?_⟩)
  have hp : 0 ≤ ∏ i ∈ A, fac t θ mark i := prod_nonneg fun i _ => fac_nonneg ht hθ mark i
  by_cases h3 : #A ≤ 3
  · have e1 : (kept (fun n => ¬ n ≤ 3) E Q : Family J V) A = fun _ => 0 :=
      funext fun y => ite_eq_right (not_not.2 h3)
    have e2 : act (fun i : {i // i ∈ A} => slots χ mark i) (fun _ => (0:ℝ)) = fun _ => 0 := by
      funext x; simp [act]
    rw [Family.mass, Family.act, e1, e2]
    simpa [size] using hp
  · have e1 : (kept (fun n => ¬ n ≤ 3) E Q : Family J V) A = joint E Q :=
      funext fun y => ite_eq_left h3
    have hc : Fintype.card {i // i ∈ A} = #A := Fintype.card_coe A
    have h4 := h.high {i // i ∈ A} (by omega) (by have := card_le_card hA; omega) (fun i => mark i)
      ((marks_part mark A).trans hk)
    rw [Family.mass, Family.act, e1]
    exact h4.trans (le_of_eq (prod_coe_sort A (fac t θ mark)))

/-- The second moments of the corrected tables. -/
theorem Small.third_gram (h : Small E Q χ t θ m k) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hE : LinearOn E Q)
    (h1 : E (fun _ => 1) = 1) (mark : J → Bool) (hm : 2 * Fintype.card J ≤ m)
    (hk : 2 * marks mark ≤ k) :
    Four (bend (fun j : J ⊕ J => j.isLeft = true)
      (act (slots χ (Sum.elim mark mark)) (pairMean (fun n => n ≤ 3) E Q E)))
        ((4 * Fintype.card J : ℝ) ^ (2 * Fintype.card J) * (∏ i, fac t θ mark i) ^ 2) := by
  have hf := fac_nonneg ht hθ (Sum.elim mark mark)
  have hcard : Fintype.card (J ⊕ J) = 2 * Fintype.card J := by rw [Fintype.card_sum]; ring
  have z := isCross_four.gram_act (I := J) (I' := J) (fun n => n ≤ 3) E Q (E' := E)
    (fun x => hE (J ⊕ J) x) (slots χ (Sum.elim mark mark))
    (c := fun A => ∏ i ∈ A, fac t θ (Sum.elim mark mark) i) fun A w _ =>
      h.block (J := J ⊕ J) (Sum.elim mark mark) Sum.isLeft w ((card_le_univ A).trans (by omega))
        ((marks_double mark).trans_le hk)
  refine four_mono z ?_
  set s := Fintype.card J
  have hp : 0 ≤ ∏ i, fac t θ (Sum.elim mark mark) i := prod_nonneg fun i _ => hf i
  have h2 (S : Finset (J ⊕ J)) : size (act (fun i : {i // i ∈ S} => slots χ (Sum.elim mark mark) i)
      fun x : {i // i ∈ S} → V => E (removed (fun n => n ≤ 3) E Q x)) *
        expo (cross Sum.isLeft (level (fun n => n ≤ 3) fun A =>
          ∏ i ∈ A, fac t θ (Sum.elim mark mark) i)) Sᶜ ≤
            (2 * s : ℝ) ^ (2 * s) * ∏ i, fac t θ (Sum.elim mark mark) i := by
    have hS : #S + #Sᶜ = 2 * s := by rw [card_add_card_compl, hcard]
    have a1 := h.third_mean (J := J ⊕ J) ht hθ hE h1 (Sum.elim mark mark) S (by omega)
      ((marks_double mark).trans_le hk)
    have a2 : expo (cross Sum.isLeft (level (fun n => n ≤ 3) fun A =>
        ∏ i ∈ A, fac t θ (Sum.elim mark mark) i)) Sᶜ ≤
          (#Sᶜ : ℝ) ^ #Sᶜ * ∏ i ∈ Sᶜ, fac t θ (Sum.elim mark mark) i := by
      refine expo_le fun A _ _ => ?_
      have := prod_nonneg fun i (_ : i ∈ A) => hf i
      unfold cross level cut
      split_ifs <;> exact ⟨by first | exact this | exact le_rfl, by first | exact le_rfl | exact this⟩
    have a3 : 0 ≤ expo (cross Sum.isLeft (level (fun n => n ≤ 3) fun A =>
        ∏ i ∈ A, fac t θ (Sum.elim mark mark) i)) Sᶜ := expo_nonneg fun A _ _ => by
      have := prod_nonneg fun i (_ : i ∈ A) => hf i
      unfold cross level cut
      split_ifs <;> first | exact this | exact le_rfl
    have p1 : 0 ≤ ∏ i ∈ S, fac t θ (Sum.elim mark mark) i := prod_nonneg fun i _ => hf i
    have p2 : 0 ≤ ∏ i ∈ Sᶜ, fac t θ (Sum.elim mark mark) i := prod_nonneg fun i _ => hf i
    refine (mul_le_mul a1 a2 a3 (by positivity)).trans ?_
    have b1 : (#S : ℝ) ≤ 2 * s := by exact_mod_cast (by omega : #S ≤ 2 * s)
    have b2 : (#Sᶜ : ℝ) ≤ 2 * s := by exact_mod_cast (by omega : #Sᶜ ≤ 2 * s)
    calc _ = (#S : ℝ) ^ #S * (#Sᶜ : ℝ) ^ #Sᶜ * ((∏ i ∈ S, fac t θ (Sum.elim mark mark) i) *
          ∏ i ∈ Sᶜ, fac t θ (Sum.elim mark mark) i) := by ring
      _ ≤ (2 * s : ℝ) ^ #S * (2 * s : ℝ) ^ #Sᶜ * ((∏ i ∈ S, fac t θ (Sum.elim mark mark) i) *
          ∏ i ∈ Sᶜ, fac t θ (Sum.elim mark mark) i) := by gcongr
      _ = _ := by rw [← pow_add, hS, prod_mul_prod_compl]
  refine (sum_le_sum fun S _ => h2 S).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_finset, hcard, nsmul_eq_mul, Fintype.prod_sum_type]
  change _ * (_ * ((∏ i, fac t θ mark i) * ∏ i, fac t θ mark i)) = _
  rw [show (4 * s : ℝ) = 2 * (2 * s) by ring, mul_pow 2 (2 * s : ℝ)]
  push_cast; ring

/-- The restriction to a set of tables. -/
theorem four_restrict {α : Type} [Fintype α] {M : α → α → ℝ} {c : ℝ} (h : Four M c) (p : α → Prop)
    [Fintype {a // p a}] (h0 : ∀ a b, ¬ p a → M a b = 0) :
    Four (fun a b : {a // p a} => M a b) c := by
  classical
  refine ⟨h.1, le_trans ?_ h.2⟩
  have sub (F : α → ℝ) : ∑ a : {a // p a}, F a = ∑ a with p a, F a :=
    (sum_subtype _ (fun a => by simp) F).symm
  have e (b b' : α) : ∑ a : {a // p a}, M a b * M a b' = ∑ a, M a b * M a b' := by
    rw [sub fun a => M a b * M a b']
    exact sum_filter_of_ne fun a _ ha => by
      by_contra hn
      exact ha (by rw [h0 a b hn, zero_mul])
  refine Real.sqrt_le_sqrt ?_
  simp only [e, Fintype.sum_prod_type]
  rw [sub fun b => ∑ b' : {a // p a}, (∑ a, M a b * M a b') ^ 2]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset p univ) fun b _ _ =>
    sum_nonneg fun b' _ => sq_nonneg _).trans (sum_le_sum fun b _ => ?_)
  rw [sub fun b' => (∑ a, M a b * M a b') ^ 2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset p univ) fun b' _ _ => sq_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start
end
