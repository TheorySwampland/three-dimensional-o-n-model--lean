module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Scale.Cut

/-! Below the intermediate scale every endpoint has spare width. Above it the last update provides the same saving. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

def allowance (P : Param) (X : ℝ) := (P.M:ℝ)^61 * top X

variable [Fintype ι]

def saved (P : Param) (W X : ℝ) (t : ℕ) (s : State ι) : Finset ι :=
  if (P.M:ℝ)^t ≤ W * step X then univ else latest s t

namespace Range
variable (h : Range P W X J) {d : ℕ}
include h

theorem save_card (hp : P.Fits) (hc : Marks x P.L (W*step X) d)
    (hr : Reach (switched P W J x A) 0 P.J (initial (whole ι)) t s) :
    d ≤ #(saved P W X t s) := by
  unfold saved
  split
  · rw [card_univ]; exact hc.card
  rename_i ha
  have ht := le_of_not_ge ha
  exact hc.latest hp h.large (h.exponent.le.trans slack'_le) hr (h.after ht) ht

theorem bonus_ratio : bonus X ≤ allowance P X := by
  have hx := h.ratio.le
  have ha := step_ge hx
  rw [allowance,top_eq hx]
  exact (bonus_le hx).trans ((le_mul_of_one_le_right (by linarith) ha).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.large.base.le)))

theorem rise (ht : t ≤ P.J) :
    (P.M:ℝ)^t ≤ allowance P X * (P.M:ℝ)^(min t J) := by
  have hm := h.positive
  have h₁ := (bonus_one h.ratio.le).trans h.bonus_ratio
  rcases le_total t J with h'|h'
  · rw [min_eq_left h']
    exact le_mul_of_one_le_left (by positivity) h₁
  rw [min_eq_right h']
  refine (h.large.low_at ht).trans ?_
  rw [h.scale,allowance,mul_right_comm _ (top X)]
  exact mul_le_mul_of_nonneg_right h.small.high (zero_le_one.trans (top_ge h.ratio.le))

theorem rise_small (ht : (P.M:ℝ)^t ≤ W*step X) :
    (P.M:ℝ)^t * bonus X ≤ allowance P X * (P.M:ℝ)^(min t J) := by
  have hm := h.positive
  have hw := h.width
  have ha := step_ge h.ratio.le
  rcases le_total t J with h'|h'
  · rw [min_eq_left h',mul_comm]
    exact mul_le_mul_of_nonneg_right h.bonus_ratio (by positivity)
  rw [min_eq_right h',allowance,mul_right_comm _ (top X),top_eq h.ratio.le,← mul_assoc]
  exact mul_le_mul (ht.trans (mul_le_mul_of_nonneg_right h.small.high (by positivity)))
    (bonus_le h.ratio.le) (zero_le_one.trans (bonus_one h.ratio.le)) (by positivity)

theorem slot (ht : t ≤ P.J) {a b : ℕ} (ha : a ≤ b) (hb : a ≤ min t J)
    {v : ℝ} (hv' : v ≤ bonus X) (hs : v = 1 ∨ (P.M:ℝ)^t ≤ W*step X ∨ b = t) :
    (P.M:ℝ)^((t:ℝ)-b) * v ≤ allowance P X * (P.M:ℝ)^(((min t J:ℕ):ℝ)-a) := by
  have hm := h.positive
  have ht' := (bonus_one h.ratio.le).trans h.bonus_ratio
  have hr : 0 ≤ allowance P X := by linarith
  by_cases he : b = t
  · rw [he,sub_self,Real.rpow_zero,one_mul]
    exact (hv'.trans h.bonus_ratio).trans (le_mul_of_one_le_right hr
      (Real.one_le_rpow h.large.base.le (sub_nonneg.mpr (Nat.cast_le.mpr hb))))
  have hl : (P.M:ℝ)^t * v ≤ allowance P X * (P.M:ℝ)^(min t J) := by
    rcases hs with rfl|hs|hs
    · rw [mul_one]; exact h.rise ht
    · exact (mul_le_mul_of_nonneg_left hv' (by positivity)).trans (h.rise_small hs)
    contradiction
  rw [Real.rpow_sub hm,Real.rpow_sub hm,Real.rpow_natCast,Real.rpow_natCast,
    Real.rpow_natCast,Real.rpow_natCast,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) hl (by positivity) (pow_le_pow_right₀ h.large.base.le ha)

end Range

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
