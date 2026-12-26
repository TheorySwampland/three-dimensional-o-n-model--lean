module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.OrderCost

/-! Choice of the dyadic rank cutoff and common price as powers of the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open Filter Ladder Finset


variable {r l u : ℕ} {A U C v ζ x : ℝ}

def level (u r : ℕ) := (Nat.log 2 r + 1) * u

def rate (u : ℕ) (ζ : ℝ) (r : ℕ) := ((2:ℝ)^level u r)^(-(ζ/8000))

theorem rate_pos (u : ℕ) (ζ : ℝ) (r : ℕ) : 0 < rate u ζ r := by unfold rate; positivity

theorem order_two (hr : 2 ≤ r) (u : ℕ) :
    (r:ℝ)^u ≤ 2^level u r ∧ (2:ℝ)^level u r ≤ (r:ℝ)^(2*u) := by
  have h₁ : (r:ℝ) < 2 ^ (Nat.log 2 r + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two r
  have h₂ : (2:ℝ) ^ Nat.log 2 r ≤ r := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : r ≠ 0)
  have h₃ : (2:ℝ) ≤ r := by exact_mod_cast hr
  rw [level,pow_mul,pow_mul]
  refine ⟨pow_le_pow_left₀ (by positivity) h₁.le _,
    pow_le_pow_left₀ (by positivity) ?_ _⟩
  rw [pow_succ,sq]
  exact mul_le_mul h₂ h₃ zero_le_two (Nat.cast_nonneg _)

theorem rate_le (hr : 2 ≤ r) (hζ : 0 < ζ) (hx : x ≤ (u:ℝ) * (ζ/8000)) :
    rate u ζ r ≤ (r:ℝ)^(-x) := by
  have h₀ : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) (order_two hr u).1
    (show -(ζ/8000) ≤ 0 by linarith)).trans ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul r.cast_nonneg]
  exact Real.rpow_le_rpow_of_exponent_le h₀ (by linarith)

def exponent (u : ℕ) : ℝ := 2*u + 13

theorem level_price (hr : 2 ≤ r) (u : ℕ) :
    (2:ℝ)^level u r * (r:ℝ)^(-exponent u) * (r:ℝ)^13 ≤ 1 := by
  have h : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (order_two hr u).2
    (by positivity)) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast,← Real.rpow_natCast _ 13,← Real.rpow_add h,← Real.rpow_add h]
  rw [show ((2*u:ℕ):ℝ) + -exponent u + ((13:ℕ):ℝ) = 0 by unfold exponent; push_cast; ring,
    Real.rpow_zero]

/-- A coarse bound on all fixed powers in one application of the jump estimate. -/
theorem insertion_le {V : Type} (Λ : Insert.Scale V) (hr : 2 ≤ r) (hL : Λ.L ≤ r)
    (hv : (r:ℝ)^(-0.03:ℝ) ≤ Λ.v) (hU : 0 ≤ U)
    (hc : U*16^3*(1+C)^4 ≤ (r:ℝ)) :
    U * (r:ℝ)^3 * Lift.price Λ * (1+C)^4 ≤ (r:ℝ)^13 := by
  have hr₁ : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hr₀ := zero_lt_one.trans_le hr₁
  have h₁ : (Λ.v^6)⁻¹ ≤ (r:ℝ)^6 := by
    have h₂ : (r:ℝ)⁻¹ ≤ Λ.v := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num : -(1:ℝ) ≤ -0.03)).trans hv
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr Λ.v_pos.le)
      ((inv_anti₀ (by positivity) h₂).trans_eq (inv_inv _)) _
  have h₃ : (Lift.rankBase Λ : ℝ)^3 ≤ (16 * (r:ℝ))^3 := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 16 hL) _
  have h₄ : Lift.price Λ ≤ (r:ℝ)^6 * (16*r)^3 :=
    mul_le_mul h₁ h₃ (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ (by positivity))
    (by positivity)).trans ?_
  calc
    _ = U*16^3*(1+C)^4 * (r:ℝ)^12 := by ring
    _ ≤ (r:ℝ) * r^12 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
