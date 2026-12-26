module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Scale.Cost

/-! The second scale cancels against the extra time allowed for the late layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

variable {n m R d : ℕ} {z ρ : ℝ}

namespace Range

variable (h : Range P W X J)
include h

theorem scalar (R : ℕ) :
    (R/P.L)^P.ρ * (P.L / P.M^P.J)^P.ρ * fee P X ≤ (R/W)^P.ρ * (P.M:ℝ)^295 := by
  have hm := h.positive
  have hw := zero_lt_one.trans_le h.width
  have ht := zero_lt_one.trans_le (top_ge h.ratio.le)
  have hl := hw.trans_le h.width_le
  have he : R / P.L * (P.L / P.M^P.J) * allowance P X =
      R / W * (P.L / P.M^P.J * (P.M:ℝ)^61) := by
    rw [h.scale,allowance]
    field_simp
  have hd : P.L / P.M^P.J * (P.M:ℝ)^61 ≤ (P.M:ℝ)^122 := by
    rw [show 122 = 61+61 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr h.large.high)
      (by positivity)
  have hd' : (P.L / P.M^P.J * (P.M:ℝ)^61)^P.ρ ≤ (P.M:ℝ)^244 := by
    refine (Real.rpow_le_rpow (by positivity) hd (zero_le_one.trans h.power)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h.large.base.le) h.limit).trans_eq ?_
    rw [Real.rpow_two,← pow_mul]
  have ha := (zero_le_one.trans (bonus_one h.ratio.le)).trans h.bonus_ratio
  rw [fee,← mul_assoc,← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) ha,he,Real.mul_rpow (by positivity) (by positivity),
    show 295 = 244+51 by rfl,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by positivity)) (by positivity)

theorem per_point (R : ℕ) (hz : 0 ≤ z) (hn : 1 ≤ (n:ℝ)) (he : (P.M:ℝ) = (n:ℝ)^20) :
    (n:ℝ)^48 * (z * (R/P.L)^P.ρ) * (P.L / P.M^P.J)^P.ρ * fee P X ≤
      ((n^4:ℕ):ℝ)^3488 * (z * (R/W)^P.ρ) := by
  have hw := h.width
  have hd : (n:ℝ)^48 * (P.M:ℝ)^295 ≤ ((n^4:ℕ):ℝ)^3488 := by
    rw [he,← pow_mul,← pow_add,Nat.cast_pow,← pow_mul]
    exact pow_le_pow_right₀ hn (by decide)
  calc
    _ = (n:ℝ)^48 * z * ((R/P.L)^P.ρ * (P.L / P.M^P.J)^P.ρ * fee P X) := by ring
    _ ≤ (n:ℝ)^48 * z * ((R/W)^P.ρ * (P.M:ℝ)^295) :=
      mul_le_mul_of_nonneg_left (h.scalar R) (by positivity)
    _ = (n:ℝ)^48 * (P.M:ℝ)^295 * (z * (R/W)^P.ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

end Range

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
