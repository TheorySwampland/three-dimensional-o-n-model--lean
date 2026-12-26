module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Mirror

/-! Uniform comparison of mirror powers with the inputs of the scalar polynomial estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Filter

variable {A ε η C C₁ κ : ℝ} {R r g W n : ℕ}

/-- Even order used in the polynomial estimate, with its parameter j set to 2r. -/
def order (K r : ℕ) : ℕ := 4000 * (K+1) * r

/-- The largest multiple of r needed in the scalar mirror moments. -/
def multiple (K : ℕ) : ℕ := 2 + 8 * (4000 * (K+1))

theorem order_even (K r : ℕ) : Even (order K r) := by
  refine ⟨2000 * (K+1) * r, ?_⟩
  unfold order
  ring

theorem order_cast (K r : ℕ) :
    (order K r:ℝ) = 2000 * ((K:ℝ)+1) * ((2*r:ℕ):ℝ) := by
  unfold order
  push_cast
  ring

theorem order_le (K r : ℕ) : 2*r + 8 * order K r = multiple K * r := by
  unfold order multiple
  ring

theorem order_allowed (hκ : 0 ≤ κ) (hA : 2 ≤ (A-3)*κ) (K : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ {R g W : ℕ}, Scales A R r g W →
      ∀ n ≤ multiple K * r, (n:ℝ) ≤ ((R:ℝ)/W)^κ := by
  filter_upwards [eventually_ge_atTop (multiple K)] with r hr R g W h n hn
  exact (Nat.cast_le.mpr (hn.trans (Nat.mul_le_mul_right r hr))).trans
    ((by rw [Nat.cast_mul, sq] : ((r*r:ℕ):ℝ) ≤ (r:ℝ)^2).trans (h.long hκ hA))

theorem scalar_factors (h₁ : 1 ≤ C₁) (K : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ n ≤ multiple K * r,
      C₁^n * (n:ℝ)^((n:ℝ)/2) ≤ (r:ℝ)^(0.52*(n:ℝ)) := by
  filter_upwards [eventually_ge_atTop 1,
    exp_const C₁ (by norm_num : (0:ℝ) < 0.01),
    Screen.late_power (multiple K) (by norm_num : (1:ℝ) < 1.02)] with r hr hc hk n hn
  rw [Real.rpow_one] at hk
  have h : (n:ℝ) ≤ (r:ℝ)^(1.02:ℝ) :=
    (Nat.cast_le.mpr hn).trans (by rw [Nat.cast_mul]; exact hk)
  refine exp_mul hr (exp_pow hr (zero_le_one.trans h₁) hc n le_rfl)
    ((Real.rpow_le_rpow (by positivity) h (show 0 ≤ (n:ℝ)/2 by positivity)).trans_eq
      (Real.rpow_mul (Nat.cast_nonneg r) _ _).symm) (by positivity) ?_
  linarith

/-- Exponent paid for every exceptional slot in the scalar mirror estimate. -/
def extra (A C : ℝ) := (A+2) * C

theorem Scales.scalar (h : Scales A R r g W) (hε : 0 < ε) (hη : 0 < η)
    (hC : 1 ≤ C) (hu : extra A C * (ε+η) ≤ 0.01)
    (hn : C₁^n * (n:ℝ)^((n:ℝ)/2) ≤ (r:ℝ)^(0.52*(n:ℝ))) (t : ℕ) :
    C₁^n * (n:ℝ)^((n:ℝ)/2) * ((R:ℝ)/W)^(C*((ε+η)*n + t)) ≤
      (r:ℝ)^(0.53 * n + extra A C * t) := by
  have hc₀ := zero_le_one.trans hC
  have hp : 0 ≤ C*((ε+η)*n + t) := by positivity
  refine exp_mul h.r_pos hn
    ((Real.rpow_le_rpow (by positivity) h.ratio_top hp).trans_eq
      (Real.rpow_mul (Nat.cast_nonneg r) _ _).symm) (by positivity) ?_
  unfold extra at *
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)]

theorem pure_power (hr : 1 ≤ r) (n : ℕ) :
    (r:ℝ)^(0.53*n + (0:ℝ)) ≤ (((2*r:ℕ):ℝ)^(0.53:ℝ))^n := by
  rw [add_zero, Real.rpow_mul_natCast (Nat.cast_nonneg r)]
  exact pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by norm_num)) _

theorem mixed_power (hr : 1 ≤ r) {z : ℝ} (hz : 0 ≤ z) (f n : ℕ) :
    (r:ℝ)^(0.53*((f+n:ℕ):ℝ) + z) ≤ ((r:ℝ)^z)^2 *
      ((2*r:ℕ):ℝ)^(0.53*((f:ℝ)+n)) := by
  rw [Nat.cast_add, add_comm _ z, Real.rpow_add (Nat.cast_pos.mpr hr)]
  exact mul_le_mul (le_self_pow₀ (Real.one_le_rpow (cast_one hr) hz) (by decide))
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by positivity))
      (by positivity) (by positivity)

theorem polynomial_cost (D : ℝ) (hD : 0 < D) :
    ∀ᶠ r : ℕ in atTop, ∀ {a f : ℕ}, a ≤ 2*r → f ≤ 2*r → ∀ z : ℝ,
      D^(2*r) * (r:ℝ)^z * ((2*r:ℕ):ℝ)^(0.28*(a:ℝ) + 0.265*(f:ℝ)) ≤
        (r:ℝ)^score r a f z 0.0001 := by
  filter_upwards [eventually_ge_atTop 1,
    exp_allow (show (0:ℝ) ≤ (D*2)^2 by positivity)
      (by norm_num : (0:ℝ) < 0.0001)] with r hr h a f ha hf z
  have ha' : (a:ℝ) ≤ 2*r := by exact_mod_cast ha
  have hf' : (f:ℝ) ≤ 2*r := by exact_mod_cast hf
  let x : ℝ := 0.28*(a:ℝ) + 0.265*(f:ℝ)
  have hx : (2:ℝ)^x ≤ 2^(2*r) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    unfold x
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hr' := (Nat.cast_pos (α := ℝ)).mpr hr
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg r)]
  calc
    _ ≤ D^(2*r) * (r:ℝ)^z * (2^(2*r) * (r:ℝ)^x) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (by positivity))
        (by positivity)
    _ = ((D*2)^2)^r * (r:ℝ)^(x+z) := by rw [Real.rpow_add hr' x z, ← pow_mul, mul_pow]; ring
    _ ≤ _ := by
      refine exp_mul hr h (le_refl _) (by positivity) ?_
      unfold score x
      linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
