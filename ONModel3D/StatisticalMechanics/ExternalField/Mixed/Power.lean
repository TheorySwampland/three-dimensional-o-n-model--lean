module

public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Action
public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Square

/-! Exponential decay for the first two powers of the components. Each
square costs half of the decay rate and half of the remaining field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed

open MeasureTheory LeeYang

variable {N : ℕ+} {β : ℝ} {m n : ℕ}

theorem length_nonneg (x : Site) : 0 ≤ length x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem length_comm (x y : Site) : length (x - y) = length (y - x) := by
  unfold length
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Int.cast_sub, abs_sub_comm]

/-- Decay of the covariance of two fixed powers. -/
def HasPower (N : ℕ+) (β : ℝ) (m n : ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ a e : Fin N, a ≠ e → ∀ (Λ : Finset Site) (w A : Profile N), Admissible a e κ w A →
      ∀ x y : ↥Λ, ∀ j k : Fin N, j ≠ a → k ≠ a →
        |covariance (action β Λ w A) (fun η => ((η x).val j)^m) (fun η => ((η y).val k)^n)| ≤
          C * Real.exp (-(c * length (x.val - y.val)))

theorem HasPower.swap (h : HasPower N β m n) : HasPower N β n m := by
  intro κ hκ
  obtain ⟨c, C, hc, hC, hb⟩ := h κ hκ
  refine ⟨c, C, hc, hC, fun a e hae Λ w A hw x y j k hj hk => ?_⟩
  rw [covariance_comm, length_comm]
  exact hb a e hae Λ w A hw y x k j hk hj

theorem hasPower_one (h : HasDecay N β) : HasPower N β 1 1 := by
  intro κ hκ
  obtain ⟨c, C, hc, hC, hb⟩ := h κ hκ
  refine ⟨c, C, hc, hC, fun a e hae Λ w A hw x y j k hj hk => ?_⟩
  obtain ⟨_, h1, h2⟩ := hb a e hae Λ w A hw x y
  simp only [pow_one]
  exact (h2 j k hj hk).trans h1

theorem HasPower.square (h : HasPower N β 1 n) : HasPower N β 2 n := by
  intro κ hκ
  obtain ⟨c, C, hc, hC, hb⟩ := h (κ/2) (half_pos hκ)
  let τ := min 1 (κ/2)
  have hτ : 0 < τ := lt_min zero_lt_one (half_pos hκ)
  refine ⟨c/2, 8*C/τ + 4*τ, half_pos hc, by positivity, fun a e hae Λ w A hw x y j k hj hk => ?_⟩
  let d := length (x.val - y.val)
  let q := Real.exp (-(c/2 * d))
  have hd : 0 ≤ d := length_nonneg _
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hs : Real.exp (-(c * d)) = q * q := by
    rw [← Real.exp_add]
    exact congrArg _ (by ring)
  have ht : τ * q ≤ 1 := (mul_le_of_le_one_right hτ.le hq1).trans (min_le_left _ _)
  have hr : τ * q ≤ κ/2 := (mul_le_of_le_one_right hτ.le hq1).trans (min_le_right _ _)
  have hy (η : Pattern N Λ) : |((η y).val k)^n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_component_le y k η)
  refine (square_le (δ := C * Real.exp (-(c * d))) (continuous_action β Λ w A)
    (continuous_component x j) ((continuous_component y k).pow n) (abs_component_le x j) hy
    (mul_pos hτ hq) ht fun r hr' => ?_).trans ?_
  · have hu := hb a e hae Λ _ A (admissible_bump hw hκ x.val hj
      (t := r) (by rw [abs_of_nonneg hr'.1]; exact hr'.2.trans hr)) x y j k hj hk
    simp only [pow_one] at hu
    rw [show (fun η => action β Λ w A η + r * (η x).val j) = action β Λ (w + bump x.val j r) A from
      funext fun η => (action_bump β w A x j r η).symm]
    exact hu
  · rw [hs]
    refine le_of_eq ?_
    change 8 * (C * (q*q)) / (τ*q) + 4 * (τ*q) = (8*C/τ + 4*τ) * q
    field_simp

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed
end
