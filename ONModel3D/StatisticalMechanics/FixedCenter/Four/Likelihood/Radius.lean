module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Bound

/-! Bounds for the two successive radii in each rate and the last
radius in the terminal strength. The initial radius is one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

def safe (T : Fin m → ℝ) : Prop := ∀ j, T j ∈ Set.Icc (1/2) 2

variable {T T' : Fin m → ℝ}

theorem safe.prev (h : safe T) (j : Fin m) :
    Polar.prev T j ∈ Set.Icc (1/2) 2 := by
  unfold Polar.prev
  split
  · norm_num
  · exact h _

theorem safe.last (h : safe T) :
    Polar.last T ∈ Set.Icc (1/2) 2 := by
  unfold Polar.last
  split
  · exact h _
  · norm_num

theorem safe.lower (h : safe T) (hΔ : 0 < Δ) (j : Fin m) :
    1/(4*Δ) ≤ Polar.rate Δ T j := by
  have hp := mul_le_mul (h j).1 (h.prev j).1 (by norm_num) (by linarith only [(h j).1])
  rw [Polar.rate, div_le_div_iff₀ (by positivity) hΔ]
  linarith only [mul_le_mul_of_nonneg_right hp hΔ.le]

theorem prev_close (hd : 0 ≤ d) (ht : ∀ j, |T j - T' j| ≤ d) (j : Fin m) :
    |Polar.prev T j - Polar.prev T' j| ≤ d := by
  unfold Polar.prev
  split
  · simpa using hd
  · exact ht _

theorem last_close (hd : 0 ≤ d) (ht : ∀ j, |T j - T' j| ≤ d) :
    |Polar.last T - Polar.last T'| ≤ d := by
  unfold Polar.last
  split
  · exact ht _
  · simpa using hd

theorem rate_close (h : safe T) (h' : safe T') (hΔ : 0 < Δ) (hd : 0 ≤ d)
    (ht : ∀ j, |T j - T' j| ≤ d) (j : Fin m) :
    |Polar.rate Δ T j - Polar.rate Δ T' j| ≤ 4*d/Δ := by
  have h₁ : |T j| ≤ 2 := abs_le.mpr ⟨by linarith only [(h j).1], (h j).2⟩
  have h₂ : |Polar.prev T' j| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [(h'.prev j).1], (h'.prev j).2⟩
  rw [Polar.rate, Polar.rate, ← sub_div, abs_div, abs_of_pos hΔ]
  refine div_le_div_of_nonneg_right ?_ hΔ.le
  rw [show T j * Polar.prev T j - T' j * Polar.prev T' j =
    T j * (Polar.prev T j - Polar.prev T' j) + Polar.prev T' j * (T j - T' j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul h₁ (prev_close hd ht j) (abs_nonneg _) zero_le_two)
    (mul_le_mul h₂ (ht j) (abs_nonneg _) zero_le_two)).trans_eq (by ring)

theorem last_le (h' : safe T') (hd : 0 ≤ d) (ht : ∀ j, |T j - T' j| ≤ d) :
    Polar.last T ≤ Polar.last T' * Real.exp (2*d) := by
  have hu := (abs_le.mp (last_close hd ht)).2
  have hl := h'.last.1
  have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*d))
    (by linarith only [hl] : 0 ≤ Polar.last T')
  linarith only [hu, hp, mul_le_mul_of_nonneg_right hl hd]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
