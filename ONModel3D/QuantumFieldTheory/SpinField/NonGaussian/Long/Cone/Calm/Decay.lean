module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Rung
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Bed

/-! The choice of the parameters of the layers. First the separation is a small power of the ratio of
the scales, then the order of the moment is large, and last the scale of the linearisation decays
slowly. With these choices the cost of a layer is a negative power of the ratio of the scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open Qualification (amplitude amplitude_pos)

variable {β γ : ℝ}

/-- The parameters of the layers, with the three conditions on the exponents. -/
structure Tuned (β γ : ℝ) (T m : ℕ) (α κ : ℝ) : Prop where
  odd : Odd (m+2)
  two : 2 ≤ T
  alpha : 0 < α
  kappa : 0 < κ
  first : κ ≤ α
  event : κ ≤ γ/4
  apart : ∀ t : ℕ, ((((2:ℝ)^t)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(t/T))^(3*(m+2)) * ((2:ℝ)^t)^24 *
    ((2:ℝ)^t)^(-(γ/2*m))) ≤ ((2:ℝ)^t)^(-κ)
  close : ∀ t : ℕ, ((((2:ℝ)^t)^(-α))^(m+1))⁻¹ * ((2:ℝ)^(t/T))^(-β) ≤ (2:ℝ)^β * ((2:ℝ)^t)^(-κ)

theorem exists_tuned (hβ : 0 < β) (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    ∃ (T m : ℕ) (α κ : ℝ), Tuned β γ T m α κ := by
  obtain ⟨T₀,hT₀⟩ := exists_nat_ge (24/γ)
  let T := T₀ + 2
  have hT : (0:ℝ) < T := by positivity
  have hTγ : 24 ≤ γ*T := by
    have h₁ : 24/γ ≤ (T:ℝ) := hT₀.trans (by simp only [T]; push_cast; linarith)
    rwa [div_le_iff₀ hγ,mul_comm] at h₁
  obtain ⟨m₀,hm₀⟩ := exists_nat_ge (120/γ)
  let m := 2*m₀+1
  have hm : 120 ≤ γ*m := by
    have h₁ : 120/γ ≤ (m:ℝ) := hm₀.trans (by simp only [m]; push_cast; linarith [(Nat.cast_nonneg m₀ : (0:ℝ) ≤ m₀)])
    rwa [div_le_iff₀ hγ,mul_comm] at h₁
  have hm₁ : (0:ℝ) < (m:ℝ)+1 := by positivity
  let α := min (γ/8) (β/(2*T*((m:ℝ)+1)))
  have hα : 0 < α := lt_min (by positivity) (by positivity)
  let κ := min α (β/(2*T))
  have hκ : 0 < κ := lt_min hα (by positivity)
  have hκα : κ ≤ α := min_le_left _ _
  have hαγ : α ≤ γ/8 := min_le_left _ _
  have hαβ : α*((m:ℝ)+1) ≤ β/(2*T) := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hm₁.le).trans_eq ?_
    field_simp
  have hU (t : ℕ) : (1:ℝ) ≤ 2^t := one_le_pow₀ one_le_two
  have hp (t : ℕ) : (0:ℝ) < 2^t := by positivity
  have hup (t : ℕ) : (2:ℝ)^(t/T) ≤ ((2:ℝ)^t)^(1/(T:ℝ)) := by
    rw [← Real.rpow_natCast 2 t,← Real.rpow_mul zero_le_two,← Real.rpow_natCast 2 (t/T)]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [mul_one_div,le_div_iff₀ hT]
    exact_mod_cast Nat.div_mul_le_self t T
  have hlow (t : ℕ) : ((2:ℝ)^t)^(1/(T:ℝ)) ≤ 2 * (2:ℝ)^(t/T) := by
    rw [← pow_succ',← Real.rpow_natCast 2 t,← Real.rpow_mul zero_le_two,← Real.rpow_natCast 2 (t/T+1)]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [mul_one_div,div_le_iff₀ hT]
    have := Nat.lt_div_mul_add (a := t) (b := T) (by omega)
    have h₂ : t ≤ (t/T+1)*T := by rw [add_mul,one_mul]; omega
    exact_mod_cast h₂
  have hinv (t : ℕ) : ((((2:ℝ)^t)^(-α))^(m+1))⁻¹ = ((2:ℝ)^t)^(α*((m:ℝ)+1)) := by
    rw [← Real.rpow_mul_natCast (hp t).le,← Real.rpow_neg (hp t).le]
    congr 1
    push_cast
    ring
  refine ⟨T,m,α,κ,⟨⟨m₀+1,by omega⟩,by omega,hα,hκ,hκα,by linarith,fun t => ?_,fun t => ?_⟩⟩
  · have h₁ : ((2:ℝ)^(t/T))^(3*(m+2)) ≤ ((2:ℝ)^t)^(3*((m:ℝ)+2)/T) := by
      refine (pow_le_pow_left₀ (by positivity) (hup t) _).trans_eq ?_
      rw [← Real.rpow_mul_natCast (hp t).le]
      congr 1
      push_cast
      ring
    rw [hinv]
    calc _ ≤ ((2:ℝ)^t)^(α*((m:ℝ)+1)) * (((2:ℝ)^t)^(3*((m:ℝ)+2)/T) * ((2:ℝ)^t)^((24:ℕ):ℝ) *
          ((2:ℝ)^t)^(-(γ/2*m))) := by
          rw [Real.rpow_natCast]
          gcongr
      _ = ((2:ℝ)^t)^(α*((m:ℝ)+1) + (3*((m:ℝ)+2)/T + ((24:ℕ):ℝ) + -(γ/2*m))) := by
          rw [← Real.rpow_add (hp t),← Real.rpow_add (hp t),← Real.rpow_add (hp t)]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le (hU t) ?_
          have h₂ : 3*((m:ℝ)+2)/T ≤ γ*((m:ℝ)+2)/8 := by
            rw [div_le_div_iff₀ hT (by norm_num)]
            nlinarith [mul_le_mul_of_nonneg_right hTγ (by positivity : 0 ≤ (m:ℝ)+2)]
          have h₃ : α*((m:ℝ)+1) ≤ γ/8*((m:ℝ)+1) := mul_le_mul_of_nonneg_right hαγ hm₁.le
          push_cast
          linarith
  · have h₁ : ((2:ℝ)^(t/T))^(-β) ≤ (2:ℝ)^β * ((2:ℝ)^t)^(-(β/T)) := by
      have h₂ : ((2:ℝ)^t)^(1/(T:ℝ))/2 ≤ (2:ℝ)^(t/T) := by linarith [hlow t]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₂ (by linarith)).trans_eq ?_
      rw [Real.div_rpow (by positivity) zero_le_two,← Real.rpow_mul (hp t).le,div_eq_mul_inv,
        ← Real.rpow_neg zero_le_two,neg_neg,mul_comm]
      congr 2
      ring
    rw [hinv]
    calc _ ≤ ((2:ℝ)^t)^(α*((m:ℝ)+1)) * ((2:ℝ)^β * ((2:ℝ)^t)^(-(β/T))) := by gcongr
      _ = (2:ℝ)^β * ((2:ℝ)^t)^(α*((m:ℝ)+1) + -(β/T)) := by rw [Real.rpow_add (hp t)]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hU t) ?_) (by positivity)
          have h₂ : κ ≤ β/(2*T) := min_le_right _ _
          have h₃ : β/T = β/(2*T) + β/(2*T) := by field_simp; norm_num
          linarith

namespace Tuned
variable {T m : ℕ} {α κ : ℝ} (h : Tuned β γ T m α κ)
include h

omit h in
theorem powers {t : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2*((2:ℝ)^t)^(-(γ/2))) :
    x^m ≤ 2^m * ((2:ℝ)^t)^(-(γ/2*m)) := by
  refine (pow_le_pow_left₀ hx hx' m).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  congr 2
  ring

/-- A layer costs a negative power of the ratio of the scales. -/
theorem rate_le (hγ : 0 < γ) {t : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2*((2:ℝ)^t)^(-(γ/2))) :
    rate m t (t/T) β (((2:ℝ)^t)^(-α)) (((2:ℝ)^t)^(γ/4)) x ≤
      (2 + 3*2^m + 2^β) * ((2:ℝ)^t)^(-κ) := by
  have hU : (1:ℝ) ≤ 2^t := one_le_pow₀ one_le_two
  have h₁ : ((2:ℝ)^t)^(-α) ≤ ((2:ℝ)^t)^(-κ) :=
    Real.rpow_le_rpow_of_exponent_le hU (neg_le_neg h.first)
  have h₂ : (((2:ℝ)^t)^(γ/4))⁻¹ ≤ ((2:ℝ)^t)^(-κ) := by
    rw [← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hU (neg_le_neg h.event)
  have hx₂ : x ≤ 2 := hx'.trans (by
    have := Real.rpow_le_one_of_one_le_of_nonpos hU (show -(γ/2) ≤ 0 by linarith)
    linarith)
  have h₃ : x^(m+1) + x^m ≤ 3*2^m * ((2:ℝ)^t)^(-(γ/2*m)) := by
    have := powers (m := m) hx hx'
    rw [pow_succ]
    nlinarith [pow_nonneg hx m]
  have h₄ := h.apart t
  have h₅ := h.close t
  unfold rate
  have hz : 0 ≤ ((((2:ℝ)^t)^(-α))^(m+1))⁻¹ := by positivity
  have h₆ : ((((2:ℝ)^t)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(t/T))^(3*(m+2)) * ((2:ℝ)^t)^24 * (x^(m+1) + x^m)) ≤
      3*2^m * ((2:ℝ)^t)^(-κ) := by
    calc _ ≤ ((((2:ℝ)^t)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(t/T))^(3*(m+2)) * ((2:ℝ)^t)^24 *
          (3*2^m * ((2:ℝ)^t)^(-(γ/2*m)))) := by gcongr
      _ = 3*2^m * (((((2:ℝ)^t)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(t/T))^(3*(m+2)) * ((2:ℝ)^t)^24 *
          ((2:ℝ)^t)^(-(γ/2*m)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)
  rw [mul_add]
  linarith

/-- The lowest layer costs a negative power of the record scale. -/
theorem bed_le (hγ : 0 < γ) {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ} {x B : ℝ}
    (hb : (amplitude ν (2^v))⁻¹ ≤ B * ((2:ℝ)^v)^3) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (hx' : x ≤ 2*((2:ℝ)^v)^(-(γ/2))) :
    bedRate ν v m (v/T) β (((2:ℝ)^v)^(-α)) (((2:ℝ)^v)^(γ/4)) x ≤
      (2 + 2*2^m*B + 2^β) * ((2:ℝ)^v)^(-κ) := by
  have hU : (1:ℝ) ≤ 2^v := one_le_pow₀ one_le_two
  have h₁ : ((2:ℝ)^v)^(-α) ≤ ((2:ℝ)^v)^(-κ) :=
    Real.rpow_le_rpow_of_exponent_le hU (neg_le_neg h.first)
  have h₂ : (((2:ℝ)^v)^(γ/4))⁻¹ ≤ ((2:ℝ)^v)^(-κ) := by
    rw [← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hU (neg_le_neg h.event)
  have hx₂ : x ≤ 2 := hx'.trans (by
    have := Real.rpow_le_one_of_one_le_of_nonpos hU (show -(γ/2) ≤ 0 by linarith)
    linarith)
  have h₃ : x^(m+1) ≤ 2*2^m * ((2:ℝ)^v)^(-(γ/2*m)) := by
    have := powers (m := m) hx hx'
    rw [pow_succ]
    nlinarith [pow_nonneg hx m]
  have h₄ := h.apart v
  have h₅ := h.close v
  have h₇ : ((2:ℝ)^v)^12 * (amplitude ν (2^v))⁻¹ ≤ B * ((2:ℝ)^v)^24 := by
    calc _ ≤ ((2:ℝ)^v)^12 * (B * ((2:ℝ)^v)^3) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = B * ((2:ℝ)^v)^15 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU (by norm_num)) hB
  unfold bedRate
  have hz : 0 ≤ ((((2:ℝ)^v)^(-α))^(m+1))⁻¹ := by positivity
  have h₆ : ((((2:ℝ)^v)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(v/T))^(3*(m+2)) * ((2:ℝ)^v)^12 * (amplitude ν (2^v))⁻¹ * x^(m+1)) ≤
      2*2^m*B * ((2:ℝ)^v)^(-κ) := by
    calc _ = ((((2:ℝ)^v)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(v/T))^(3*(m+2)) *
          (((2:ℝ)^v)^12 * (amplitude ν (2^v))⁻¹) * x^(m+1)) := by ring
      _ ≤ ((((2:ℝ)^v)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(v/T))^(3*(m+2)) * (B * ((2:ℝ)^v)^24) *
          (2*2^m * ((2:ℝ)^v)^(-(γ/2*m)))) := by gcongr
      _ = 2*2^m*B * (((((2:ℝ)^v)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(v/T))^(3*(m+2)) * ((2:ℝ)^v)^24 *
          ((2:ℝ)^v)^(-(γ/2*m)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)
  rw [mul_add]
  linarith

end Tuned
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
