module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Bulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The contrast separation absorbs the fine contribution before
the square root. The remaining fixed constants are then absorbed in
the transfer to the wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Real

/-- Divide by the contrast and keep enough slack for the square
root and a later transfer from the mirror to a wall. -/
theorem mirror_gain {g A C ζ : ℝ} (hg : 0 < g) (hg' : g ≤ 1/40) (hA : 6 ≤ A)
    (hC : 0 ≤ C) (hζ : 0 < ζ) (hζ' : ζ ≤ g) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
    ∀ θ φ U f : ℝ, θ ≤ 2*g → θ+ζ ≤ φ → 0 ≤ U → 0 ≤ f →
    d^θ/3*f ≤ C*d^φ*f + C*d^(20*g)*U^2 + C*d^(A-1) →
    sqrt f ≤ d^(6*g)*U + d^(A/3) := by
  obtain ⟨δ,hδ,hδ',h⟩ := absorb_log (6*C) 0 hζ
  refine ⟨δ,hδ,hδ',?_⟩
  intro d hd hdδ θ φ U f hθ hφ hU hf hbound
  have hd₁ := hdδ.trans hδ'
  have h₀ := h _ hd hdδ
  rw [pow_zero, mul_one] at h₀
  have hp (a b : ℝ) (hab : b+ζ ≤ a) : C*d^a ≤ d^b/6 := by
    have h₁ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hab) hC
    rw [Real.rpow_add hd] at h₁
    linarith only [h₁, mul_le_mul_of_nonneg_right h₀ (Real.rpow_nonneg hd.le b)]
  have h₁ := mul_le_mul_of_nonneg_right (hp φ θ hφ) hf
  have h₂ := mul_le_mul_of_nonneg_right
    (hp (20*g) (θ+12*g) (by linarith only [hg,hθ,hζ'])) (sq_nonneg U)
  have h₃ := hp (A-1) (θ+2*(A/3)) (by linarith only [hθ, hg', hζ', hA])
  rw [Real.rpow_add hd] at h₂ h₃
  have h₄ : f ≤ d^(12*g)*U^2 + d^(2*(A/3)) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hd θ)
    linarith only [hbound,h₁,h₂,h₃]
  have hpow (x : ℝ) : d^(x*2) = (d^x)^2 := by rw [Real.rpow_mul hd.le, Real.rpow_two]
  rw [show 12*g = 6*g*2 by ring, show 2*(A/3) = A/3*2 by ring,
    hpow, hpow] at h₄
  rw [Real.sqrt_le_iff]
  have hp₀ := mul_nonneg (mul_nonneg (Real.rpow_nonneg hd.le (6*g)) hU)
    (Real.rpow_nonneg hd.le (A/3))
  exact ⟨by positivity, h₄.trans (by linarith only [hp₀])⟩

theorem wall_gain {g A C : ℝ} (hg : 0 < g) (hA : 0 < A) (hC : 0 ≤ C) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ → ∀ U : ℝ, 0 ≤ U →
    C * (d^(A/2) + (d^(6*g)*U + d^(A/3))) ≤ d^(5*g)*U + d^(A/4) := by
  obtain ⟨δ,hδ,hδ',h⟩ := absorb_power C (5*g) (6*g) (by linarith)
  obtain ⟨ε,hε,_,h'⟩ := absorb_power (2*C) (A/4) (A/3) (by linarith)
  refine ⟨min δ ε, lt_min hδ hε, (min_le_left _ _).trans hδ', ?_⟩
  intro d hd hd' U hU
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd'
  have h₃ := mul_le_mul_of_nonneg_right (h _ hd h₁) hU
  have h₄ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd (h₁.trans hδ')
    (by linarith only [hA] : A / 3 ≤ A / 2)) hC
  linarith only [h₃,h₄,h' _ hd h₂]

/-- Each step may look either at the same time or one fixed block
further down the chain. The input array is needed on a triangle. -/
theorem absorb {g d : ℝ} {M n : ℕ} (hd : 0 < d) (hd' : d ≤ 1/4)
    (hM : 1 ≤ M) (hn : 10*(M : ℝ) ≤ g*n) (hs : d^(5*g) ≤ 1/2)
    (U : ℕ → ℕ → ℝ) (h₀ : ∀ i ≤ n, U 0 i ≤ 1)
    (hstep : ∀ v i, v+i < n →
      U (v+1) i ≤ d^(5*g)*max (U v i) (U v (i+1)) + d^(25*(M:ℝ))) :
    U n 0 ≤ d^(8*(M:ℝ)) := by
  let r := d^(5*g)
  let e := d^(25*(M:ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg hd.le _
  have he : 0 ≤ e := Real.rpow_nonneg hd.le _
  have hiter (v i : ℕ) (hi : v+i ≤ n) : U v i ≤ r^v + 2*e := by
    induction v generalizing i with
    | zero =>
      rw [pow_zero]
      exact (h₀ i (by omega)).trans (le_add_of_nonneg_right (by positivity))
    | succ v ih =>
      have hm := max_le (ih i (by omega)) (ih (i+1) (by omega))
      have h₁ := mul_le_mul_of_nonneg_left hm hr
      have h₂ : r*e ≤ (1/2)*e := mul_le_mul_of_nonneg_right hs he
      refine (hstep v i (by omega)).trans ?_
      change r * max _ _ + e ≤ _
      rw [pow_succ]
      linarith only [h₁,h₂]
  have hd₁ : d ≤ 1 := hd'.trans (by norm_num)
  have h₂ : r^n ≤ e := by
    unfold r e
    rw [← Real.rpow_mul_natCast hd.le]
    refine Real.rpow_le_rpow_of_exponent_ge hd hd₁ ?_
    linarith only [hn, Nat.cast_nonneg (α := ℝ) M]
  have h₃ : e ≤ d^(8*(M:ℝ))*d := by
    have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
    refine le_trans (b := d^(8*(M:ℝ) + 1)) ?_ ?_
    · exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith only [hm])
    rw [Real.rpow_add hd, Real.rpow_one]
  have h₄ := mul_le_mul_of_nonneg_left hd' (Real.rpow_nonneg hd.le (8*(M:ℝ)))
  linarith only [hiter n 0 le_rfl, h₂, h₃, h₄, Real.rpow_nonneg hd.le (8*(M:ℝ))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
