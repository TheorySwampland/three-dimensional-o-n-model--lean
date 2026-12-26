module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Merge.Marks

/-! The second scale is the original width times the square of the separation used for renewal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

def slack : ℝ := 1/10^11
def slack' : ℝ := 1/10^20
def step (X : ℝ) := X ^ (1/2000:ℝ)
def top (X : ℝ) := X ^ (1/1000:ℝ)

theorem slack_pos : 0 < slack := by norm_num [slack]
theorem slack'_pos : 0 < slack' := by norm_num [slack']
theorem slack'_le : slack' ≤ 1/2 := by norm_num [slack']

theorem step_ge (hx : 1 ≤ X) : 1 ≤ step X := Real.one_le_rpow hx (by norm_num)

theorem step_lt (hx : 1 < X) : 1 < step X := Real.one_lt_rpow hx (by norm_num)

theorem top_eq (hx : 1 ≤ X) : top X = step X * step X := by
  rw [top,step,← Real.rpow_add (zero_lt_one.trans_le hx)]
  norm_num

theorem bonus_le (hx : 1 ≤ X) : bonus X ≤ step X :=
  Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem top_ge (hx : 1 ≤ X) : 1 ≤ top X := Real.one_le_rpow hx (by norm_num)

theorem top_le (hx : 1 ≤ X) : top X ≤ X := by
  exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/1000:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one _)

/-- Layer data for the combined history. -/
structure Range (P : Param) (W X : ℝ) (J : ℕ) : Prop where
  ratio : 1 < X
  width : 1 ≤ W
  scale : P.L = W * top X
  exponent : P.ε = slack'
  lower : X^slack ≤ (P.M:ℝ)
  upper : (P.M:ℝ)^61 ≤ step X
  small : Levels P.M W J
  large : Levels P.M P.L P.J
  power : 1 ≤ P.ρ
  limit : P.ρ ≤ 2

namespace Range

variable (h : Range P W X J)
include h

theorem positive : 0 < (P.M:ℝ) := zero_lt_one.trans h.large.base

theorem width_le : W ≤ P.L := (le_mul_of_one_le_right
  (zero_le_one.trans h.width) (top_ge h.ratio.le)).trans_eq h.scale.symm

theorem stages : J ≤ P.J := by
  have ht := h.large.high
  rw [h.scale,top_eq h.ratio.le,← mul_assoc] at ht
  have hs := step_ge h.ratio.le
  have hw := h.width
  have hh : W * step X ≤ (P.M:ℝ)^P.J :=
    le_of_mul_le_mul_right (ht.trans (by rw [mul_comm ((P.M:ℝ)^61)]; gcongr; exact h.upper)) (by linarith)
  apply le_of_not_gt
  intro he
  exact (pow_lt_pow_right₀ h.large.base he).not_ge
    (h.small.low.trans ((le_mul_of_one_le_right (by linarith) hs).trans hh))

theorem after (hl : W * step X ≤ (P.M:ℝ)^l) : J < l := by
  have hw := zero_lt_one.trans_le h.width
  by_contra! nh
  exact (lt_mul_of_one_lt_right hw (step_lt h.ratio)).not_ge (hl.trans (h.small.low_at nh))

end Range

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
