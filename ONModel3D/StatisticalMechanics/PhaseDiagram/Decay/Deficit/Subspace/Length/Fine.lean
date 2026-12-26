module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Count
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Length.Appell

/-! The fourth moment of the full vector on a product of frequency bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Filter Table.Moment

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b C : ℝ} {R r k f : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {T : Finset (Fin f)} {l : Fin f → Fin M.B}

namespace Band

variable (D : Band M k b T l)

/-- Contracting first or removing all cumulants first gives the same reading. -/
theorem table_eq (y : M.Position T l) (σ : SpinConfiguration N) :
    D.table i j ν y σ = Tensor.appell (state ν.toMeasure) (D.field i j ν y) id σ := by
  let S (e) := cell (origin p) (D.d e) (y.val e)
  exact (appell_sum S (fun e => D.H e (y.val e))
    (Q := fun _ => signalAt i j ν R) expectation_state (Mirror.state_one ν)
    (fun _ => signal_bound _ _ _ _) σ).symm

theorem fourth (hb : 1 ≤ b) (h : Directions i j ν R C) (hf : f ≤ 2*r)
    (y : M.Position T l) :
    (∫ σ, (D.table i j ν y σ)^4 ∂ν.toMeasure) ≤
      (∏ e, 4 * (8*(r:ℝ))^5 * D.weight C e)^4 := by
  simp_rw [D.table_eq]
  have hu := light_appell (D.row_light hb h y) (n := 8*r)
    (by rw [Fintype.card_fin]; omega)
  push_cast at hu
  exact hu

theorem raw (hb : 1 ≤ b) (h : Directions i j ν R C) (hf : f ≤ 2*r) :
    (∫ σ, squares (D.table i j ν) σ ^ 2 ∂ν.toMeasure) ≤
      ((75 * (R:ℝ)^3)^f * (∏ e, 4 * (8*(r:ℝ))^5 * D.weight C e)^2)^2 := by
  let G := D.table i j ν
  let Y := M.Position T l
  have hi (y : Y) : Bounded (G y) := (D.front _).bounded
  have hint : (∫ σ, squares G σ ^ 2 ∂ν.toMeasure) ≤
      ∫ σ, (Fintype.card Y:ℝ) * ∑ y, G y σ ^ 4 ∂ν.toMeasure := by
    refine integral_mono (((squares_bounded hi).pow 2).integrable _)
      (((Bounded.sum _ fun y => (hi y).pow 4).const_mul _).integrable _) fun σ => ?_
    have h₁ := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Y)) (f := fun y => G y σ ^ 2)
    simpa only [squares, card_univ, ← pow_mul] using h₁
  rw [integral_const_mul, integral_finsetSum _ fun y _ => ((hi y).pow 4).integrable _] at hint
  have h₂ := sum_le_card_nsmul (univ : Finset Y) _ _ (fun y _ => D.fourth hb h hf y)
  rw [nsmul_eq_mul, card_univ] at h₂
  refine hint.trans ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_assoc, ← sq]
  conv_rhs => rw [mul_pow, ← pow_mul _ 2 2]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (M.position_count T l) 2) (by positivity)

def rowCost (C b : ℝ) : ℝ := 75 * (4 * 8^5 * C * (9*b))^2

theorem dimension_cost (C : ℝ) :
    (75 * (R:ℝ)^3)^f * (∏ e, 4 * (8*(r:ℝ))^5 * D.weight C e)^2 =
      (rowCost C b * (r:ℝ)^10)^f * D.volume^(-(3:ℝ)) := by
  rw [D.dimension_eq, ← prod_pow,
    show (75 * (R:ℝ)^3)^f = ∏ _ : Fin f, 75 * (R:ℝ)^3 by simp,
    show (rowCost C b * (r:ℝ)^10)^f = ∏ _ : Fin f, rowCost C b * (r:ℝ)^10 by simp,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rw [weight, mul_pow, mul_pow C, div_pow, Real.sq_sqrt (by positivity)]
  unfold rowCost
  ring

/-- Absorbing a polynomial product dimension into the raw fourth moment used
by the scalar estimate. -/
theorem fine_moment (hb : 1 ≤ b) (h : Directions i j ν R C) (hf : f ≤ 2*r)
    (hc : rowCost C b ≤ r) {L : ℕ} {q : ℝ} (hl : 22 + q ≤ L)
    (hD : D.volume^(-(3:ℝ)) ≤ (r:ℝ)^(q*r)) :
    FineMoment ν.toMeasure (D.table i j ν) r L := by
  have hr := M.scales.r_pos
  have h₁ : rowCost C b * (r:ℝ)^10 ≤ (r:ℝ)^11 := by
    rw [show (r:ℝ)^11 = (r:ℝ)*(r:ℝ)^10 by ring]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have h₂ : (rowCost C b * (r:ℝ)^10)^f ≤ (r:ℝ)^(22*(r:ℝ)) := by
    refine (pow_le_pow_left₀ (by unfold rowCost; positivity) h₁ f).trans ?_
    rw [← pow_mul, ← Real.rpow_natCast]
    refine exp_mono hr ?_
    have hf' : (f:ℝ) ≤ 2*r := by exact_mod_cast hf
    push_cast
    linarith
  have h₃ := D.raw hb h hf
  rw [D.dimension_cost] at h₃
  refine h₃.trans ?_
  rw [show (4:ℕ) = 2*2 by decide, pow_mul ((r:ℝ)^(L*r))]
  have hnn := D.volume_pos
  refine pow_le_pow_left₀ (by unfold rowCost; positivity) ?_ 2
  rw [← pow_mul, ← Real.rpow_natCast (r:ℝ) (L*r*2)]
  refine exp_mul hr h₂ hD (Real.rpow_nonneg D.volume_pos.le _) ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) L]

end Band

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
