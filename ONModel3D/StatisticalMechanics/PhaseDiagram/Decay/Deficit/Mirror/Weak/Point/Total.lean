module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Point.Price

/-! Absorb all powers of the merge ratio into the per-side budget. -/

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

theorem Range.total (h : Range P W X J) (R m : ℕ) (hz : 0 ≤ z) (hn : 1 ≤ (n:ℝ))
    (he : (P.M:ℝ) = (n:ℝ)^20) {q : ℝ} (hq : 0 ≤ q) (d : ℕ) :
    (n:ℝ)^(48*m) * (z * (R/P.L)^P.ρ)^m * (P.L / ((n:ℝ)^20)^P.J)^(P.ρ*m) *
        (fee P X^m * q / bonus X^d) * bonus X^d ≤
      ((n^4:ℕ):ℝ)^(3488*m) * (z * (R/W)^P.ρ)^m * q := by
  have hm := h.positive
  have hl := h.width.trans h.width_le
  have ha := (zero_le_one.trans (bonus_one h.ratio.le)).trans h.bonus_ratio
  have hb := zero_lt_one.trans_le (bonus_one h.ratio.le)
  rw [← he,Real.rpow_mul_natCast (by positivity),mul_assoc _ (_ / _) (_^d),
    div_mul_cancel₀ _ (by positivity),← mul_assoc _ (_^m) q,pow_mul,pow_mul,
    ← mul_pow,← mul_pow,← mul_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold fee; positivity) (h.per_point R hz hn he) _) hq

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
