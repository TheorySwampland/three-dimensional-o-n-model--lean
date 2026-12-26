module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Fixed

/-! Taking the largest penalized price over all exceptional sets. The sets
may depend on the squared radii and no separate conditional entropy estimate
for their choice is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset MeasureTheory
open Split (Box base plus mass law base_weight plus_weight)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D p C : ℝ} {d w : V → ℝ}

/-- Decrease the power of an exponential moment using the convexity of exp. -/
theorem reduce_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hp : 1 < p) {L : ℝ} {f : Ω → ℝ} (hi : Integrable (fun x => Real.exp (p * f x)) μ)
    (h : (∫ x, Real.exp (p * f x) ∂μ) ≤ Real.exp L) :
    (∫ x, Real.exp (f x) ∂μ) ≤ Real.exp (L / p) := by
  have hp0 := zero_lt_one.trans hp
  have ha := (inv_pos.mpr hp0).le
  have hb : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)
  have hg : Integrable (fun x => Real.exp (p * f x - L)) μ := by
    simp only [Real.exp_sub]
    exact hi.div_const _
  have he (x : Ω) : Real.exp (f x - L / p) ≤
      p⁻¹ * Real.exp (p * f x - L) + (1 - p⁻¹) := by
    have hk := convexOn_exp.2 (Set.mem_univ (p * f x - L)) (Set.mem_univ 0) ha hb (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hk
    rwa [mul_sub, inv_mul_cancel_left₀ hp0.ne', inv_mul_eq_div] at hk
  rw [← div_le_one (Real.exp_pos _), ← integral_div]
  simp_rw [← Real.exp_sub]
  refine (integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le)
    ((hg.const_mul _).add (integrable_const (1 - p⁻¹))) (.of_forall he)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hg.const_mul _) (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_const_mul]
  simp only [Real.exp_sub, integral_div]
  linarith only [mul_le_of_le_one_right ha ((div_le_one (Real.exp_pos _)).mpr h)]

/-- Deterministic penalty per exceptional site before paying for the choice
of the subset. -/
def penalty (D p C : ℝ) : ℝ := (charge D p C + Real.log 2) / p

theorem penalty_pos (D : ℝ) (hp : 1 < p) (hC : 0 ≤ C) : 0 < penalty D p C := by
  have hp0 := zero_lt_one.trans hp
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold penalty charge
  positivity

theorem fixed_bound (h : Network u v J D) (hd : Box d) (hp : 1 < p) (hC : 0 ≤ C)
    (hst : Stable u v J p (1/2) C) (s : E → ℝ) (B : Finset V) :
    (∫ w, Real.exp (A u v J s d B w) ∂law d (base u v J d)) ≤
      Real.exp (penalty D p C * B.card +
        Real.log (mass d (plus u v J (fun e => p * s e) d) / mass d (base u v J d)) / p) := by
  have hb := base_weight u v J d
  have := hb.prob hd
  have hi := hb.integrable hd (((continuous_A h s d B).const_mul p).rexp.continuousOn)
  refine (reduce_power (f := A u v J s d B) hp hi (fixed_power h hd hp hC hst s B)).trans_eq ?_
  rw [penalty, add_div, div_mul_eq_mul_div]

def price (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (L : ℝ) (w : V → ℝ) : ℝ :=
  univ.sup' ⟨∅, mem_univ _⟩ fun B : Finset V => A u v J s d B w - L * B.card

theorem continuous_price (h : Network u v J D) (s : E → ℝ) (d : V → ℝ) (L : ℝ) :
    Continuous (price u v J s d L) :=
  Continuous.finset_sup'_apply _ fun B _ => (continuous_A h s d B).sub continuous_const

theorem le_price (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (L : ℝ) (w : V → ℝ) (B : Finset V) :
    A u v J s d B w - L * B.card ≤ price u v J s d L w :=
  le_sup' (fun B : Finset V => A u v J s d B w - L * B.card) (mem_univ B)

theorem exists_price (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (L : ℝ) (w : V → ℝ) :
    ∃ B : Finset V, price u v J s d L w = A u v J s d B w - L * B.card := by
  obtain ⟨B, _, hB⟩ := exists_mem_eq_sup' (s := univ) ⟨∅, mem_univ _⟩
    (fun B : Finset V => A u v J s d B w - L * B.card)
  exact ⟨B, hB⟩

theorem price_nonneg (h : Network u v J D) (s : E → ℝ) (L : ℝ) (hw : w ∈ Set.Icc 0 d) :
    0 ≤ price u v J s d L w := by
  have hi := le_price u v J s d L w ∅
  simp only [card_empty, Nat.cast_zero, mul_zero, sub_zero] at hi
  exact (A_nonneg h s ∅ hw).trans hi

theorem exp_price_le (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (L : ℝ) (w : V → ℝ) :
    Real.exp (price u v J s d L w) ≤
      ∑ B : Finset V, Real.exp (-(L * B.card)) * Real.exp (A u v J s d B w) := by
  obtain ⟨B, hB⟩ := exists_price u v J s d L w
  rw [hB, sub_eq_add_neg, add_comm, Real.exp_add]
  exact single_le_sum (f := fun T : Finset V => Real.exp (-(L * T.card)) *
    Real.exp (A u v J s d T w)) (fun _ _ => by positivity) (mem_univ B)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
