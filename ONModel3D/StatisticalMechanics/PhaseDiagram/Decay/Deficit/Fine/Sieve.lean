module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Volume

/-! Counting failures of the projection test in boxes centered independently at each label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

/-- Sum by a finite choice of witness. Restrictions on the positions need not
be disjoint. -/
theorem cover {α β : Type} {X : Finset α} {I : Finset β} {f : α → ℝ}
    {P : β → α → Prop} [∀ b x, Decidable (P b x)] {B : ℝ}
    (hf : ∀ x ∈ X, 0 ≤ f x) (hp : ∀ x ∈ X, ∃ b ∈ I, P b x)
    (hb : ∀ b ∈ I, ∑ x ∈ X with P b x, f x ≤ B) :
    ∑ x ∈ X, f x ≤ (#I:ℝ) * B := by
  classical
  calc _ ≤ ∑ x ∈ X, ∑ b ∈ I, if P b x then f x else 0 := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨b,hi,h⟩ := hp x hx
        have h₀ : 0 ≤ f x := hf _ hx
        simpa only [ite_eq_left h] using
          single_le_sum (f := fun b => if P b x then f x else 0)
            (fun _ _ => by split <;> linarith) hi
    _ ≤ _ := by
        rw [sum_comm]
        simp only [← sum_filter]
        simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hb

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L M K : ℝ} {d : ι → ℕ}
  {z o : ι → Site} {D S : Finset ι} {X : Finset (ι → Site)} {t : ι → Line ι}

theorem one_le_margin {a : ℕ} (hM : 1 ≤ M) (ha : 1 ≤ a) (hL : 1 ≤ L)
    (hd : 1 ≤ L/a) : 1 ≤ margin M L a := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hx : (L/a) ^ (1/200:ℝ) ≤ L :=
    (Real.rpow_le_self_of_one_le hd (by norm_num)).trans (div_le_self (by linarith) ha')
  rw [margin,Real.rpow_neg (by linarith),← div_eq_mul_inv,one_le_div (by positivity)]
  exact hx.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hM))

/-- Cost of the independent constraints with the chosen partners. -/
theorem cut_volume (hM : 1 ≤ M) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hd : ∀ i ∈ S, 1 ≤ d i ∧ 1 ≤ L/d i) (ht : ∀ i ∈ S, (t i).1 ∉ S)
    (hx : ∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K*L)
    (hf : ∀ x ∈ X, ∀ i ∈ S, |((t i).coord x z i:ℝ)| ≤ margin M L (d i)) :
    (#X:ℝ) ≤ ((3*K*L)^3 * M^10)^Fintype.card ι * rate S L d (1/200) := by
  have h := slice_volume (u := fun i => margin M L (d i)) (one_le_mul_of_one_le_of_one_le hK hL)
    (fun i hi => one_le_margin hM (hd i hi).1 hL (hd i hi).2) ht hx hf
  have hp : (∏ i, ((3*K*L)^3 * M^10) * if i ∈ S then (L/d i)^(-(1/200):ℝ) else 1) =
      ((3*K*L)^3 * M^10)^Fintype.card ι * rate S L d (1/200) := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.prod_ite_mem]; rfl
  refine h.trans (le_trans ?_ hp.le)
  refine prod_le_prod₀ (fun i _ => by unfold margin; split <;> positivity) fun i _ => ?_
  split
  · calc _ = (3*K*L)^3 * M^10 * (L/d i)^(-(1/200):ℝ) / K := by
          unfold margin; field_simp
      _ ≤ _ := div_le_self (by positivity) hK
  · rw [mul_one, ← mul_assoc]
    convert le_mul_of_one_le_right (by positivity : 0 ≤ (3*K*L)^3) (one_le_pow₀ hM (n := 10)) using 1
    ring

/-- Fix the offending pair and the two endpoints in each slot before
selecting the cut. -/
theorem line_volume (hM : 1 ≤ M) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hd : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ L/d i)
    (hx : ∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K*L)
    (hf : ∀ x ∈ X, ∀ i ∈ D, (t i).1 ≠ i ∧ |((t i).coord x z i:ℝ)| ≤ margin M L (d i)) :
    (#X:ℝ) ≤ ((3*K*L)^3 * M^10)^Fintype.card ι * rate D L d (1/800) := by
  have hr := rate_nonneg (D := D) (d := d) (θ := 1/800) (zero_le_one.trans hL)
  rcases X.eq_empty_or_nonempty with rfl | ⟨x,hx'⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  obtain ⟨S,hs,ht,h⟩ := cut_rate (D := D) (fun i => (t i).1)
    (fun i hi => (hf x hx' i hi).1) (zero_lt_one.trans_le hL) (d := d) fun i hi => (hd i hi).1
  exact (cut_volume hM hK hL (fun i hi => hd i (hs hi)) ht hx
    (fun y hy i hi => (hf y hy i (hs hi)).2)).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
