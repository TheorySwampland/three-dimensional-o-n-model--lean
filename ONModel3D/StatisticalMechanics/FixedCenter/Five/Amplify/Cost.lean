module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Maximum

/-! Pointwise forms of centerstep/transfer.md (3)–(5), valid for a different
exceptional set at each table. They also control the second-order visit term
arising in a noisy replica experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset
open Moderate.Exchange (tableGain tableGain_nonneg tableGain_le)
open Angular (tail visits visits_nonneg)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D L M K H : ℝ} {d w l : V → ℝ}

def budget (u v : E → V) (J t : E → ℝ) (d : V → ℝ) (B : Finset V) (L : ℝ) (w : V → ℝ) : ℝ :=
  price u v J (fun e => 2 * t e) d L w + L * B.card

theorem raised_gain_le (h : Network u v J D) (t : E → ℝ) (B : Finset V) (L : ℝ)
    (hw : w ∈ Set.Icc 0 d) :
    tableGain u v J (fun e => 2 * t e) (raised B d w) ≤ budget u v J t d B L w :=
  (raised_gain_le_A h _ B hw).trans (sub_le_iff_le_add.mp (le_price _ _ _ _ _ _ _ _))

theorem tail_le (h : Network u v J D) (hd : Split.Box d) (t : E → ℝ) (B : Finset V)
    (L K : ℝ) (hw : w ∈ Set.Icc 0 d) :
    ∑ i, tail u v J t (raised B d w) i K ≤ budget u v J t d B L w +
      Real.exp (Angular.price D 3) * Fintype.card V * Real.exp (-K) := by
  have hm := raised_mem B hw
  have ha := Angular.tail_cost h t (w := raised B d w) ⟨hm.1, hm.2.trans hd.small⟩ K
  have hn : 0 ≤ ∑ i, tail u v J t (raised B d w) i K :=
    sum_nonneg fun i _ => Angular.tail_nonneg h t hm.1 i K
  linarith only [ha, hn, raised_gain_le h t B L hw]

theorem weighted_visits_le (h : Network u v J D) (hd : Split.Box d) (t : E → ℝ)
    (B : Finset V) (L : ℝ) (hw : w ∈ Set.Icc 0 d) (hM : 0 < M) (hl : l ∈ Set.Icc 0 1) :
    ∑ i, l i * visits u v J t (raised B d w) i ≤
      M⁻¹ * budget u v J t d B L w +
        (M⁻¹ * Angular.price D (2*M)) * ∑ i, l i * raised B d w i := by
  have hm := raised_mem B hw
  have ha := Angular.visits_cost h t (w := raised B d w) ⟨hm.1, hm.2.trans hd.small⟩ hM hl
  have hn : 0 ≤ M * ∑ i, l i * visits u v J t (raised B d w) i :=
    mul_nonneg hM.le (sum_nonneg fun i _ => mul_nonneg (hl.1 i) (visits_nonneg h t hm.1 i))
  rw [mul_assoc M⁻¹, ← mul_add, ← mul_le_mul_iff_right₀ hM, mul_inv_cancel_left₀ hM.ne']
  linarith only [ha, hn, raised_gain_le h t B L hw]

theorem weighted_tail_le (h : Network u v J D) (hd : Split.Box d) (t : E → ℝ) (B : Finset V)
    (L : ℝ) (hw : w ∈ Set.Icc 0 d) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ H) :
    ∑ i, visits u v J t (raised B d w) i * l i ≤ K * ∑ i, l i +
      H * (budget u v J t d B L w +
        Real.exp (Angular.price D 3) * Fintype.card V * Real.exp (-K)) := by
  have hm := raised_mem B hw
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (tail_le h hd t B L K hw) hH))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_right (Angular.visits_le_tail h t hm.1 i hK) (hl i).1).trans ?_
  rw [add_mul, mul_comm (tail _ _ _ _ _ _ _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hl i).2 (Angular.tail_nonneg h t hm.1 i K))

def endpoint (D : ℝ) : ℝ := D + Angular.price D 2

omit [Fintype V] in
theorem endpoint_nonneg (h : Network u v J D) : 0 ≤ endpoint D :=
  add_nonneg h.nonneg (Angular.price_nonneg _ _)

theorem visits_sum_le (h : Network u v J D) (ht : ∀ e, |t e| ≤ 1 / 2)
    (hw : w ∈ Set.Icc 0 1) :
    ∑ i, visits u v J t w i ≤ endpoint D * Fintype.card V := by
  have hg := tableGain_le h.strength h.degree le_rfl
    (t := fun e => 2 * t e) (fun e => by
      rw [abs_mul, abs_of_pos zero_lt_two]
      linarith only [ht e]) (x := w) (fun i => hw.2 i)
  have ha := Angular.visits_cost h t hw one_pos (l := 1) ⟨zero_le_one, le_rfl⟩
  have hn : 0 ≤ ∑ i, visits u v J t w i :=
    sum_nonneg fun i _ => visits_nonneg h t hw.1 i
  have hs : ∑ i, w i ≤ Fintype.card V := by
    simpa only [card_univ, nsmul_eq_mul, mul_one] using
      sum_le_card_nsmul univ w 1 (fun i _ => hw.2 i)
  simp only [Pi.one_apply, one_mul, mul_one] at ha
  rw [one_pow, mul_one] at hg
  unfold endpoint
  linarith only [hg, ha, hn, mul_le_mul_of_nonneg_left hs (Angular.price_nonneg D 2)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
