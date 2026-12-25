module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Shift

/-! The second moments of the tables corrected to the third order, in the fourth Schatten norm. The
cumulants removed may belong to another state than the mean, slow/start.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start

open Finset
open Table.Partition Table.Partition.Series
open Tensor (joint)

variable {Ω V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {E : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {χ : V → ℝ} {t θ : ℝ} {m k : ℕ}

/-- The cumulants of the outer state after the removal of the low cumulants of another state. -/
def surplus (E E' : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) : Family J V :=
  (kept (fun _ => True) E' Q).add (kept (fun n => n ≤ 3) E Q).neg

omit [Fintype J] in
/-- The means of the corrected tables in another state. -/
theorem third_mean {E' : (Ω → ℝ) → ℝ} (hE : LinearOn E' Q) (h1 : E' (fun _ => 1) = 1)
    (mark : J → Bool) (S : Finset J) (hK : ∀ A ⊆ S, A.Nonempty →
      ((surplus E E' Q : Family J V).act (slots χ mark)).mass A ≤ ∏ i ∈ A, fac t θ mark i) :
    size (act (fun i : {i // i ∈ S} => slots χ mark i)
      fun x : {i // i ∈ S} → V => E' (removed (fun n => n ≤ 3) E Q x)) ≤
        (#S : ℝ) ^ #S * ∏ i ∈ S, fac t θ mark i := by
  have h2 := mass_change (J := J) (fun n => n ≤ 3) E Q (fun _ => True) E' hE (slots χ mark) S
  have h3 : (((meanTable (fun _ => True) E' E' Q : Family J V).act (slots χ mark)).mass *
      (((surplus E E' Q : Family J V).act (slots χ mark)).exp).mass) S =
        (((surplus E E' Q : Family J V).act (slots χ mark)).exp).mass S := by
    rw [Series.mul_apply, sum_eq_single_of_mem ∅ (empty_mem_powerset S)]
    · rw [sdiff_empty]
      have := appell_unit hE h1 (slots χ mark) (∅ : Finset J)
      rw [ite_eq_left rfl] at this
      exact (congrArg (· * _) this).trans (one_mul _)
    · intro A _ hA
      have := appell_unit hE h1 (slots χ mark) A
      rw [ite_eq_right hA] at this
      exact (congrArg (· * _) this).trans (zero_mul _)
  refine (h2.trans (le_of_eq h3)).trans ((Family.mass_exp _ S).trans (expo_le fun A hA hn =>
    ⟨Family.mass_nonneg _ A, hK A hA hn⟩))

/-- The second moments of the corrected tables. -/
theorem Small.third_gram (h : Small E Q χ t θ m k) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    {E' : (Ω → ℝ) → ℝ} (hE : LinearOn E' Q) (h1 : E' (fun _ => 1) = 1) (mark : J → Bool)
    (hK : ∀ A : Finset (J ⊕ J), A.Nonempty → ((surplus E E' Q : Family (J ⊕ J) V).act
      (slots χ (Sum.elim mark mark))).mass A ≤ ∏ i ∈ A, fac t θ (Sum.elim mark mark) i) (hm : 2 * Fintype.card J ≤ m)
    (hk : 2 * marks mark ≤ k) :
    Four (bend (fun j : J ⊕ J => j.isLeft = true)
      (act (slots χ (Sum.elim mark mark)) (pairMean (fun n => n ≤ 3) E Q E')))
        ((4 * Fintype.card J : ℝ) ^ (2 * Fintype.card J) * (∏ i, fac t θ mark i) ^ 2) := by
  have hf := fac_nonneg ht hθ (Sum.elim mark mark)
  have hcard : Fintype.card (J ⊕ J) = 2 * Fintype.card J := by rw [Fintype.card_sum]; ring
  have z := isCross_four.gram_act (I := J) (I' := J) (fun n => n ≤ 3) E Q (E' := E')
    (fun x => hE (J ⊕ J) x) (slots χ (Sum.elim mark mark))
    (c := fun A => ∏ i ∈ A, fac t θ (Sum.elim mark mark) i) fun A w _ =>
      h.block (J := J ⊕ J) (Sum.elim mark mark) Sum.isLeft w ((card_le_univ A).trans (by omega))
        ((marks_double mark).trans_le hk)
  refine four_mono z ?_
  set s := Fintype.card J
  have hp : 0 ≤ ∏ i, fac t θ (Sum.elim mark mark) i := prod_nonneg fun i _ => hf i
  have h2 (S : Finset (J ⊕ J)) : size (act (fun i : {i // i ∈ S} => slots χ (Sum.elim mark mark) i)
      fun x : {i // i ∈ S} → V => E' (removed (fun n => n ≤ 3) E Q x)) *
        expo (cross Sum.isLeft (level (fun n => n ≤ 3) fun A =>
          ∏ i ∈ A, fac t θ (Sum.elim mark mark) i)) Sᶜ ≤
            (2 * s : ℝ) ^ (2 * s) * ∏ i, fac t θ (Sum.elim mark mark) i := by
    have hS : #S + #Sᶜ = 2 * s := by rw [card_add_card_compl, hcard]
    have a1 := third_mean (J := J ⊕ J) (E := E) hE h1 (Sum.elim mark mark) S fun A _ hn => hK A hn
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
