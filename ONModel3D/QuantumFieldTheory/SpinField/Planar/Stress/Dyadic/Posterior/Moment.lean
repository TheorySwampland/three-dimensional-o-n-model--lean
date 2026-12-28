module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Evidence

/-! All posterior moments of a sub-Gaussian signal at the observed scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

open Filter

variable {ν : ProbabilityMeasure Ω} {c B : ℝ} {S : I → Ω → ℝ} {X : Ω → ℝ}

/-- A constant uniform in the number of reports, their values and the prior. -/
def momentCost (c B : ℝ) (d : ℕ) : ℝ :=
  (1 + (B + 1) / c) ^ d + d.factorial * B

theorem momentCost_pos (hc : 0 < c) (hB : 1 ≤ B) (d : ℕ) : 0 < momentCost c B d := by
  have : 0 < B := zero_lt_one.trans_le hB
  unfold momentCost
  positivity

private theorem large (hc : 0 < c) (hB : 1 ≤ B) {v R : ℝ} (hR : 1 ≤ R)
    (hv : 1 + (B + 1) / c < v) : v ≤ c * (v ^ 2 * R) - B * R := by
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hv' : 1 ≤ v :=
    (le_add_of_nonneg_right (show 0 ≤ (B + 1) / c by positivity)).trans hv.le
  have hcv := (div_lt_iff₀ hc).mp ((lt_add_of_pos_left _ one_pos).trans hv)
  have h₁ : v ≤ c * v ^ 2 - B := by
    nlinarith [mul_le_mul_of_nonneg_right hcv.le (zero_le_one.trans hv'),
      le_mul_of_one_le_right hB'.le hv']
  calc
    v ≤ v * R := le_mul_of_one_le_right (zero_le_one.trans hv') hR
    _ ≤ (c * v ^ 2 - B) * R := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hR)
    _ = _ := by ring

/-- Below the cutoff use the likelihood itself. Above it one exponential
from the prior offsets the worst possible loss in the evidence. -/
private theorem point (hc : 0 < c) (hB : 1 ≤ B) {R : ℝ} (hR : 1 ≤ R)
    {L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 1) (x : ℝ) (d : ℕ) :
    |x| ^ d * L ≤ Real.sqrt R ^ d *
      ((1 + (B + 1) / c) ^ d * L + (d.factorial * Real.exp (-(B * R))) *
        Real.exp (c * x ^ 2)) := by
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let v := |x| / Real.sqrt R
  have hv : 0 ≤ v := by unfold v; positivity
  have hx : |x| = Real.sqrt R * v :=
    (mul_div_cancel₀ _ (Real.sqrt_pos.mpr hR').ne').symm
  have ht : x ^ 2 = v ^ 2 * R := by
    calc
      _ = |x| ^ 2 := (sq_abs x).symm
      _ = _ := by rw [hx, mul_pow, Real.sq_sqrt hR'.le, mul_comm]
  rw [hx, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hl : v ≤ 1 + (B + 1) / c
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hl d) hL) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  have hp : v ^ d ≤ Real.exp v * d.factorial :=
    (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp v hv d)
  calc
    v ^ d * L ≤ v ^ d := mul_le_of_le_one_right (by positivity) hL'
    _ ≤ Real.exp v * d.factorial := hp
    _ ≤ Real.exp (c * x ^ 2 - B * R) * d.factorial :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by rw [ht]; exact large hc hB hR (lt_of_not_ge hl)))
        (by positivity)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

theorem evidence_scale (hB : 1 ≤ B) (hS : ∀ i, Measurable (S i))
    (hi : ∀ i, Integrable (fun ω => S i ω ^ 2) ν.toMeasure)
    (h : ∀ i, (∫ ω, S i ω ^ 2 ∂ν.toMeasure) ≤ B) (y : I → ℝ) :
    Real.exp (-(B * size y)) ≤ ∫ ω, likelihood S y ω ∂ν.toMeasure := by
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (evidence_lower hS hi h y)
  have hh : 0 ≤ ∑ i, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold size
  nlinarith [le_mul_of_one_le_left hh hB]

/-- Integrability and a numerical bound before dividing by the evidence. -/
structure Bound (ν : ProbabilityMeasure Ω) (S : I → Ω → ℝ) (y : I → ℝ)
    (X : Ω → ℝ) (d : ℕ) (A : ℝ) : Prop where
  measurable : Measurable X
  integrable : Integrable (fun ω => |X ω| ^ d * likelihood S y ω) ν.toMeasure
  le : (∫ ω, |X ω| ^ d * likelihood S y ω ∂ν.toMeasure) ≤
    A * ∫ ω, likelihood S y ω ∂ν.toMeasure

theorem moment (hc : 0 < c) (hB : 1 ≤ B) (hS : ∀ i, Measurable (S i))
    (hi : ∀ i, Integrable (fun ω => S i ω ^ 2) ν.toMeasure)
    (h : ∀ i, (∫ ω, S i ω ^ 2 ∂ν.toMeasure) ≤ B)
    (hx : Measurable X)
    (he : Integrable (fun ω => Real.exp (c * X ω ^ 2)) ν.toMeasure)
    (hb : (∫ ω, Real.exp (c * X ω ^ 2) ∂ν.toMeasure) ≤ B)
    (y : I → ℝ) (d : ℕ) :
    Bound ν S y X d (momentCost c B d * Real.sqrt (size y) ^ d) := by
  let R := size y
  let u := (1 + (B + 1) / c) ^ d
  let v := (d.factorial : ℝ) * Real.exp (-(B * R))
  let M (ω : Ω) := Real.sqrt R ^ d *
    (u * likelihood S y ω + v * Real.exp (c * X ω ^ 2))
  have hl := integrable_likelihood ν hS y
  have hm : Integrable M ν.toMeasure :=
    ((hl.const_mul u).add (he.const_mul v)).const_mul _
  have hp (ω : Ω) : |X ω| ^ d * likelihood S y ω ≤ M ω :=
    point hc hB (one_le_size y) (likelihood_pos S y ω).le (likelihood_le_one S y ω) (X ω) d
  have hu : Integrable (fun ω => |X ω| ^ d * likelihood S y ω) ν.toMeasure :=
    hm.mono_nonneg ((((continuous_abs.measurable.comp hx).pow_const d).mul (measurable_likelihood hS y)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => mul_nonneg (by positivity) (likelihood_pos S y ω).le)
      (Eventually.of_forall hp)
  refine ⟨hx, hu, (integral_mono hu hm hp).trans ?_⟩
  dsimp only [M]
  rw [integral_const_mul, integral_add (hl.const_mul u) (he.const_mul v),
    integral_const_mul, integral_const_mul]
  have h₁ := evidence_scale hB hS hi h y
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ v by unfold v; positivity)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d.factorial)) (zero_le_one.trans hB))
  refine (mul_le_mul_of_nonneg_left
    (add_le_add_right h₃ (u * ∫ ω, likelihood S y ω ∂ν.toMeasure))
    (by positivity : 0 ≤ Real.sqrt R ^ d)).trans_eq ?_
  dsimp only [momentCost, u, R]
  ring

theorem Controlled.bound (hx : Controlled ν c B X)
    (hc : 0 < c) (hB : 1 ≤ B) (hS : ∀ i, Controlled ν c B (S i)) (y : I → ℝ) (d : ℕ) :
    Bound ν S y X d (momentCost c B d * Real.sqrt (size y) ^ d) :=
  moment hc hB (fun i => (hS i).measurable) (fun i => (hS i).integrable_sq)
    (fun i => (hS i).sq) hx.measurable hx.integrable_exp hx.exp y d

theorem Bound.posterior_le {d : ℕ} {A : ℝ} {y : I → ℝ}
    (hx : Bound ν S y X d A) (hS : ∀ i, Measurable (S i)) :
    posterior ν S y (fun ω => |X ω| ^ d) ≤ A :=
  (div_le_iff₀ (evidence_pos ν hS y)).mpr hx.le

theorem Bound.abs_posterior_le {A : ℝ} {y : I → ℝ}
    (hx : Bound ν S y X 1 A) (hS : ∀ i, Measurable (S i)) :
    |posterior ν S y X| ≤ A := by
  unfold posterior
  rw [abs_div, abs_of_pos (evidence_pos ν hS y)]
  refine (div_le_iff₀ (evidence_pos ν hS y)).mpr
    (abs_integral_le_integral_abs.trans ?_)
  simpa only [pow_one, abs_mul, abs_of_pos (likelihood_pos S y _)] using hx.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
