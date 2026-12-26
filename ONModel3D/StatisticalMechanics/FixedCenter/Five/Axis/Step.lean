module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Charge
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Envelope

/-! Refill the angular variables at the current time, rotate for one step, and
forget the angles again. The conditional mean of the linear term is the drift,
so its fourth power is controlled by the vertical second charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open Real
open Split (x)
open scoped unitInterval

namespace Model

variable {V E : Type} [Fintype V] [Fintype E] (G : Model V E)
  {t h : ℝ}

theorem average_increment (t : ℝ) (hh : 0 ≤ h) (q : V → I) (i : V)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    G.average t q (fun z => (a - left G.d (swing h (fill q z)) i) ^ 4) ≤
      (1+h) * (a - x G.d q i) ^ 4 + (432*h) * G.drift t q i ^ 4 + 128 * h ^ 2 := by
  let b := a - x G.d q i
  let c := 8 * b ^ 3 * cos h * sin h
  let Z := fun z => cross G.d (fill q z) i
  have hc : Continuous Z := (continuous_apply i).comp ((continuous_cross _).comp (continuous_fill_at q))
  have hc' : Continuous (fun z => b ^ 4 + c * Z z) := continuous_const.add (hc.const_mul c)
  have hy := (continuous_apply i).comp ((continuous_left G.d).comp
    ((continuous_swing h).comp (continuous_fill_at q)))
  calc
    _ ≤ G.average t q (fun z => b ^ 4 + c * Z z + 128 * h ^ 2) := by
      refine G.average_mono t q ((continuous_const.sub hy).pow 4)
        (hc'.add continuous_const) fun z => ?_
      simpa only [left_fill, b, c, Z] using left_increment G.hd (fill q z) i ha hh
    _ = b ^ 4 + c * G.drift t q i + 128 * h ^ 2 := by
      rw [G.average_add _ _ hc' continuous_const, G.average_add _ _ continuous_const (hc.const_mul c),
        G.average_scale, G.average_const, G.average_const]
      rfl
    _ ≤ _ := by
      change b ^ 4 + c * G.drift t q i + 128 * h ^ 2 ≤
        (1+h) * b ^ 4 + (432*h) * G.drift t q i ^ 4 + 128 * h ^ 2
      unfold c
      linarith only [linear_le_fourth hh b (G.drift t q i)]

theorem average_penalty (ht : t ∈ Set.Icc 0 (π/2)) (hh : 0 ≤ h) (q : V → I)
    {a : V → ℝ} (ha : a ∈ Set.Icc 0 G.d) :
    G.average t q (fun z => penalty a (left G.d (swing h (fill q z)))) ≤
      (1+h) * penalty a (x G.d q) +
        (432 * h * G.average t q (fun z => mixed G.d (fill q z)) +
          128 * h ^ 2 * Fintype.card V) := by
  have hc (i : V) : Continuous (fun z => (a i - left G.d (swing h (fill q z)) i) ^ 4) :=
    (continuous_const.sub ((continuous_apply i).comp ((continuous_left G.d).comp
      ((continuous_swing h).comp (continuous_fill_at q))))).pow 4
  unfold penalty
  rw [G.average_sum _ _ hc]
  refine (Finset.sum_le_sum (fun i _ => G.average_increment t hh q i
    (a := a i) ⟨ha.1 i, (ha.2 i).trans (G.hd.2 i)⟩)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, add_assoc,
    mul_comm (Fintype.card V : ℝ)]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    (G.drift_sum_le ht q) (by positivity)) le_rfl)

theorem average_mixed_nonneg (ht : t ∈ Set.Icc 0 (π/2)) (q : V → I) :
    0 ≤ G.average t q (fun z => mixed G.d (fill q z)) :=
  (Finset.sum_nonneg fun i _ => pow_nonneg (G.drift_nonneg ht q i) 4).trans (G.drift_sum_le ht q)

theorem penalty_step (ht : 0 ≤ t) (hh : 0 ≤ h) (he : t+h ≤ π/2)
    (q : V → I) {a : V → ℝ} (ha : a ∈ Set.Icc 0 G.d) :
    G.average t q (fun z => price (t+h) * penalty a (left G.d (swing h (fill q z))) -
        price t * penalty a (x G.d q)) ≤
      G.average t q (fun z => 6912*h * mixed G.d (fill q z) +
        2048 * h ^ 2 * Fintype.card V) := by
  have ht' : t ∈ Set.Icc 0 (π/2) := ⟨ht, (le_add_of_nonneg_right hh).trans he⟩
  have hc : Continuous (fun z => price (t+h) * penalty a (left G.d (swing h (fill q z)))) :=
    ((continuous_penalty a).comp ((continuous_left _).comp
      ((continuous_swing _).comp (continuous_fill_at _)))).const_mul _
  have hm : Continuous (fun z => 6912*h * mixed G.d (fill q z)) :=
    ((continuous_mixed _).comp (continuous_fill_at _)).const_mul _
  rw [G.average_sub _ _ hc continuous_const, G.average_add _ _ hm continuous_const,
    G.average_scale, G.average_const, G.average_scale, G.average_const]
  have hn := G.average_mixed_nonneg ht' q
  have hc' := G.average_penalty ht' hh q ha
  have hp := mul_le_mul_of_nonneg_left hc' (price_nonneg (t+h))
  have h1 := mul_le_mul_of_nonneg_right (price_step ht hh he) (penalty_nonneg a (x G.d q))
  have h2 := mul_le_mul_of_nonneg_right (price_le ⟨add_nonneg ht hh, he⟩)
    (show 0 ≤ 432 * h * G.average t q (fun z => mixed G.d (fill q z)) +
      128 * h ^ 2 * Fintype.card V by positivity)
  linarith only [hp, h1, h2]

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
