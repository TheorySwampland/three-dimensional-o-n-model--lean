module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Scale.Time

/-! The cost of all time stamps with one bonus per crossed cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

variable [Fintype ι] {u : State ι} {d : ℕ}

def lag (t : ℕ) (s : State ι) := ∑ i, ((t:ℝ) - s.time i)

namespace Range

variable (h : Range P W X J)
include h

theorem saved_product (ht : t ≤ P.J) (hu : ∀ i, u.time i ≤ min t J)
    (hr : ∀ i, u.time i ≤ s.time i) (hd : d ≤ #(saved P W X t s)) :
    (P.M:ℝ)^lag t s * bonus X ^ d ≤
      allowance P X ^ Fintype.card ι * (P.M:ℝ)^lag (min t J) u := by
  have hm := h.positive
  have hb := bonus_one h.ratio.le
  let v := fun i => if i ∈ saved P W X t s then bonus X else 1
  have hv : ∏ i, v i = bonus X ^ #(saved P W X t s) := by
    simp only [v,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  have hv' (i) : 0 ≤ v i := by unfold v; split <;> linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hd) (by positivity :
    0 ≤ (P.M:ℝ)^lag t s)).trans ?_
  rw [← hv,lag,lag,Real.rpow_sum_of_pos hm,Real.rpow_sum_of_pos hm,
    ← card_univ,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (hv' i)) fun i _ =>
    h.slot ht (hr i) (hu i) ?_ ?_
  · unfold v; split; exact le_rfl; exact hb
  · unfold v
    split
    · rename_i hi
      unfold saved at hi
      split at hi
      · exact Or.inr (Or.inl (by assumption))
      · exact Or.inr (Or.inr (mem_filter.mp hi).2)
    · exact Or.inl rfl

theorem time_price (ht : t ≤ P.J) (hu : ∀ i, u.time i ≤ min t J)
    (hr : ∀ i, u.time i ≤ s.time i) (hd : d ≤ #(saved P W X t s)) :
    (P.M:ℝ)^(P.ρ*lag t s) * bonus X ^ d ≤
      (allowance P X ^ P.ρ) ^ Fintype.card ι * (P.M:ℝ)^(P.ρ*lag (min t J) u) := by
  have hm := h.positive
  have hb := one_le_pow₀ (bonus_one h.ratio.le) (n := d)
  have ha := (zero_le_one.trans (bonus_one h.ratio.le)).trans h.bonus_ratio
  have hh := Real.rpow_le_rpow (mul_nonneg (by positivity) (zero_le_one.trans hb))
    (h.saved_product ht hu hr hd) (zero_le_one.trans h.power)
  rw [Real.mul_rpow (by positivity) (zero_le_one.trans hb),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hm.le,← Real.rpow_mul hm.le,← Real.rpow_natCast_mul ha,mul_comm ((Fintype.card ι:ℕ):ℝ) P.ρ,Real.rpow_mul_natCast ha] at hh
  rw [mul_comm P.ρ,mul_comm P.ρ]
  exact (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hb h.power) (by positivity)).trans hh

end Range

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
