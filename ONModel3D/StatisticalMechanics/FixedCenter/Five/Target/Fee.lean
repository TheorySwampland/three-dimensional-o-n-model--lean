module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Target.Comparison

/-! Only the choice of exceptional sites and the replacement trial pay
a logarithmic factor. Their fees are combined before averaging over the
exterior law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Target

open MeasureTheory
open Split (avg law plus_weight minus_weight)
open Exchange (Cost high)
open Closure (q p slack)
open Moderate.Exchange (tableGain continuous_tableGain continuous_price)
open Amplify (raised bad edge endpoint)
open Transfer (extra)
open Passage (Ready work price)

variable {N : ℕ+} {D CL : ℝ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {P : Outer.Table N V E} {d : V → ℝ} {t b h Y : ℝ}
  {π : Measure ((V → ℝ) × (V → ℝ))} {l : ℕ}

theorem extra_eq (A : Cost N D) (t : ℝ) :
    extra A t = extra A 1 - Real.log t := by
  unfold extra Cost.loss
  rw [Real.log_one]
  ring

theorem extra_nonneg (A : Cost N D) (hd : 0 ≤ D) : 0 ≤ extra A 1 :=
  add_nonneg (A.loss_nonneg hd one_pos le_rfl)
    (mul_nonneg (zero_lt_one.trans Closure.q_gt).le A.one_nonneg)

theorem log_fee {a c Z : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hz : c ≤ Z) (t : ℝ) :
    (a - Real.log t) * c ≤ (a + 1) * ((1 + |Real.log t|) * Z) := by
  have hZ := hc.trans hz
  have hl := abs_nonneg (Real.log t)
  calc
    _ ≤ (a + |Real.log t|) * c :=
      mul_le_mul_of_nonneg_right (by linarith only [neg_le_abs (Real.log t)]) hc
    _ ≤ (a + |Real.log t|) * Z := mul_le_mul_of_nonneg_left hz (add_nonneg ha hl)
    _ ≤ _ := by linarith only [hZ, mul_nonneg (mul_nonneg ha hl) hZ]

def coefficient (A : Cost N D) (CL : ℝ) : ℝ :=
  extra A 1 + 1 + p * (D^2 / 2 + 2 * endpoint D + 1 +
    epsilon * (D + 3 + (CL+1)) + epsilon * Angular.price D (2*epsilon⁻¹))

theorem epsilon_le : 2*p*epsilon ≤ slack := by norm_num [epsilon,slack,p,q]

theorem fee_le (A : Cost N D) (hCL : 0 < CL) (hd : 0 ≤ D) {M Z c n w u e : ℝ}
    (hm : 0 ≤ M) (hc : 0 ≤ c) (hc' : c ≤ Y) (hn : t*n ≤ Y)
    (hw : w ≤ epsilon*M + Z) (hu : u ≤ M + (D+3)*Y) (he : e ≤ Y) (hY : Y ≤ Z) :
    fee A CL t c n w u e ≤ slack*M + coefficient A CL * (1 + |Real.log t|) * Z := by
  let T := (1 + |Real.log t|) * Z
  have hz := (hc.trans hc').trans hY
  have hz' : Z ≤ T := le_mul_of_one_le_left hz (le_add_of_nonneg_right (abs_nonneg _))
  have hy := hY.trans hz'
  have h₀ := epsilon_pos.le
  have h₁ := mul_nonneg h₀ (Angular.price_nonneg D (2*epsilon⁻¹))
  have h₂ : 0 ≤ endpoint D := add_nonneg hd (Angular.price_nonneg _ _)
  have h₃ : 0 ≤ D+3 := by positivity
  have hx : extra A t * c ≤ (extra A 1 + 1) * T := by
    rw [extra_eq]
    exact log_fee (extra_nonneg A hd) hc (hc'.trans hY) t
  have hl := log_fee hCL.le hc (hc'.trans hY) t
  have hw' : w ≤ epsilon*M + T := hw.trans (add_le_add le_rfl hz')
  have hu' : u ≤ M + (D+3)*T :=
    hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy h₃))
  have ha : D^2 / 2 * c + 2 * endpoint D * (t*n) + w +
      epsilon * (u + (CL - Real.log t) * c) + epsilon * Angular.price D (2*epsilon⁻¹) * e ≤
      D^2 / 2 * T + 2 * endpoint D * T + (epsilon*M + T) +
      epsilon * ((M + (D+3)*T) + (CL+1)*T) + epsilon * Angular.price D (2*epsilon⁻¹) * T := by
    exact add_le_add (add_le_add (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (hc'.trans hy) (by positivity))
        (mul_le_mul_of_nonneg_left (hn.trans hy) (by positivity))) hw')
      (mul_le_mul_of_nonneg_left (add_le_add hu' hl) h₀))
      (mul_le_mul_of_nonneg_left (he.trans hy) h₁)
  refine (add_le_add hx (mul_le_mul_of_nonneg_left ha p_pos.le)).trans ?_
  rw [mul_assoc (coefficient A CL)]
  change _ ≤ slack*M + coefficient A CL*T
  unfold coefficient
  linarith only [mul_le_mul_of_nonneg_right epsilon_le hm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Target
end
