module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Interpolate

/-! Compare consecutive signed approximations. The gain in the requested
norm is proportional to the relative length, so it can be summed from
unit lattice spacing up to the largest averaging length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth

open MeasureTheory Finset
open scoped ENNReal
open QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p P k : ℕ}

variable {m j : ℕ} {hp : 0 < p} {hP : 0 < P} {A : ℝ} {Y : C(Ω, ℝ)}
  {S : ℕ → C(Ω, ℝ)}

def loss (p k : ℕ) : ℝ := 2 * 2^(order p k)

theorem loss_pos (p k : ℕ) : 0 < loss p k := by
  unfold loss
  positivity

private theorem detail (hle : 2*p ≤ P) (hA : 0 ≤ A)
    (hl : ∀ j ≤ m, cost μ Nat.one_pos (Y - S j) ≤ A * ((2:ℝ)^j/2^m)^(order p k))
    (hh : ∀ j ≤ m, cost μ hP (S j) ≤ A * ((2:ℝ)^m/2^j)^k) (hj : j < m) :
    cost μ hp (S j - S (j+1)) ≤ 2 * (loss p k * A) * ((2:ℝ)^j/2^m) := by
  have hc : 0 < loss p k := loss_pos p k
  have h₂ : (2:ℝ)^j ≤ 2^(j+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have h₀ : 1 ≤ (2:ℝ)^(order p k) := one_le_pow₀ one_le_two
  refine interpolate (hP := hP) (k := k) hle (mul_nonneg hc.le hA) (by positivity)
    ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ one_le_two hj.le)) ?_ ?_
  · rw [show S j - S (j+1) = (Y - S (j+1)) - (Y - S j) by abel]
    refine (map_sub_le_add _ _ _).trans ((add_le_add (hl _ hj)
      ((hl _ hj.le).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) (div_le_div_of_nonneg_right h₂ (by positivity)) _) hA))).trans_eq ?_)
    simp only [loss, pow_succ (2:ℝ) j, div_pow, mul_pow]
    ring
  · rw [inv_div]
    refine (map_sub_le_add _ _ _).trans ((add_le_add (hh _ hj.le)
      ((hh _ hj).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity) h₂) _) hA))).trans ?_)
    rw [← add_mul, ← two_mul A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right zero_le_two h₀) hA) (by positivity)

theorem dyadic (hle : 2*p ≤ P) (hA : 0 ≤ A) (he : S 0 = Y)
    (hl : ∀ j ≤ m, cost μ Nat.one_pos (Y - S j) ≤ A * ((2:ℝ)^j/2^m)^(order p k))
    (hh : ∀ j ≤ m, cost μ hP (S j) ≤ A * ((2:ℝ)^m/2^j)^k) :
    cost μ hp Y ≤ (1 + 2 * loss p k) * A := by
  have hc := loss_pos p k
  have hs (j : ℕ) (hj : j ≤ m) :
      cost μ hp (Y - S j) ≤ 2 * (loss p k * A) * ((2:ℝ)^j/2^m) := by
    induction j with
    | zero =>
      rw [he, sub_self, map_zero]
      positivity
    | succ j ih =>
      have hl' := ih (Nat.le_of_lt hj)
      have hu := detail (hp := hp) hle hA hl hh (show j < m from hj)
      rw [show Y - S (j+1) = Y - S j + (S j - S (j+1)) by abel]
      refine (map_add_le_add _ _ _).trans ((add_le_add hl' hu).trans_eq ?_)
      rw [pow_succ]
      ring
  have ht := hs m le_rfl
  have hu := (cost_mono (μ := μ) (hp := hp) (hP := hP) (show p ≤ P by omega) (S m)).trans
    (hh m le_rfl)
  rw [div_self (by positivity), mul_one] at ht
  rw [div_self (by positivity), one_pow, mul_one] at hu
  refine le_trans (le_of_eq (congrArg (cost μ hp) (add_sub_cancel (S m) Y).symm)) ?_
  exact (map_add_le_add _ _ _).trans ((add_le_add hu ht).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth
end
