module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Band.Local

/-! Sum the frequency shells of `response/entropy.md` (3). Quadruple the
frequency and double the source at each step. The decay exponent absorbs
this doubling, and the amount of admissible source grows even faster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band

open Filter MeasureTheory PhaseDiagram
open Five.Band (Space reading continuous_reading massive exists_resolvent resolvent_bounds)
open scoped InnerProductSpace

variable {N : ℕ+} {β A p t L : ℝ} {F : Spin N → ℝ} {k : ℕ}

def Control (β : ℝ) (F : Spin N → ℝ) (L p t : ℝ) (k : ℕ) : Prop :=
  ∀ S : Space k →ₗ[ℝ] Space k, S.IsSymmetric → (∀ v, massive (p^2) (S v) = v) →
    (∫ σ, Real.exp (t * ⟪reading F σ,S (reading F σ)⟫_ℝ)
      ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      Real.exp (t * (L*p^decay*Fintype.card (DyadicTorus k)))

theorem control_base (hF : ∀ x, F x ^ 2 ≤ L)
    (hp : 1 ≤ p) (ht : 0 ≤ t) : Control β F L p t k := by
  intro S _ hs
  refine (integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le)
    (integrable_const (Real.exp (t * (L*p^decay*Fintype.card (DyadicTorus k))))) ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  refine .of_forall fun σ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht)
  have hp' := zero_lt_one.trans_le hp
  have hn : ‖reading F σ‖ ^ 2 ≤ L * Fintype.card (DyadicTorus k) := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [reading, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm L] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hF (σ i))
  refine ((resolvent_bounds (sq_pos_of_pos hp') hs (reading F σ)).2.trans
    (mul_le_mul (decay_base hp) hn (sq_nonneg _) (by positivity))).trans_eq ?_
  ring

private theorem next_source (hA : 0 < A) (hp : 0 < p) (ht : t ≤ radius A p) :
    2*t ≤ radius A (4*p) := by
  refine (mul_le_mul_of_nonneg_left ht zero_le_two).trans ?_
  rw [radius, radius, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (growth_step hp) (by positivity)

private theorem control_step (h : Fields β F A) (hF : Continuous F) (hA : 0 < A)
    (hp : 0 < p) (hL : unitCost A ≤ L) (ht : 0 ≤ t) (ht' : t ≤ radius A p)
    (he : ∀ᶠ k in atTop, Control β F L (4*p) (2*t) k) :
    ∀ᶠ k in atTop, Control β F L p t k := by
  have hL' := (unitCost_pos hA).trans_le hL
  filter_upwards [he, h.local_cost hF hA hp hL ht ht'] with k hk hl S hS hs
  obtain ⟨T,hT,hu⟩ := exists_resolvent (show 0 < (4*p)^2 by positivity) k
  refine Projection.add_shell (continuous_reading hF) ht hs hu (hl S hS hs)
    ((hk T hT hu).trans (Real.exp_le_exp.mpr ?_))
  have he' := mul_le_mul_of_nonneg_right (decay_step hp)
    (by positivity : 0 ≤ t*L*Fintype.card (DyadicTorus k))
  linarith only [he']

theorem Fields.control (h : Fields β F A) (hc : Continuous F) (hA : 0 < A)
    (hL : unitCost A ≤ L) (hF : ∀ x, F x ^ 2 ≤ L)
    (hp : 0 < p) (ht : 0 ≤ t) (ht' : t ≤ radius A p) :
    ∀ᶠ k in atTop, Control β F L p t k := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/p) (by norm_num : (1:ℝ) < 4)
  induction n generalizing p t with
  | zero =>
    rw [pow_zero] at hn
    exact .of_forall fun _ => control_base hF
      ((div_lt_one hp).mp hn).le ht
  | succ n ih =>
    refine control_step h hc hA hp hL ht ht' (ih (by positivity) (by positivity)
      (next_source hA hp ht') ?_)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hp, pow_succ, mul_assoc] at hn
    exact hn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band
end
