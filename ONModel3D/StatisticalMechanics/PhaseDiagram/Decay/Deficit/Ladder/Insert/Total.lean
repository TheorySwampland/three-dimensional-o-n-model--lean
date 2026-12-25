module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.General
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The sum over the ranks of the new labels: with windows of the relative width
`r ^ (-A/2)` the insertion costs a power of the first rank, positive/insert.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {b : ℕ} {A r : ℝ}

theorem exp_neg_le {x : ℝ} (hx : 0 < x) (n : ℕ) : Real.exp (-x) ≤ n.factorial / x^n := by
  have h := Real.pow_div_factorial_le_exp x hx.le n
  have h1 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hx n), inv_mul_le_iff₀ (Real.exp_pos x)]
  rwa [div_le_iff₀ h1] at h

theorem sqrt_power (hr : 0 ≤ r) (b : ℕ) : √((2*r)^b) = √(2^b) * r^((b:ℝ)/2) := by
  rw [mul_pow, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (r^b), ← Real.rpow_natCast r b,
    ← Real.rpow_mul hr]
  congr 2
  ring

/-- The far labels of the rank `r`. -/
theorem far_term (hA : 1 ≤ A) (b : ℕ) : ∃ D, 0 ≤ D ∧ ∀ r : ℝ, 1 ≤ r →
    √((2*r)^b) * Real.exp (-((1/2)^(A+1) * r^(A/2))) ≤ D * r⁻¹ := by
  let q : ℝ := (1/2)^(A+1)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨√(2^b) * ((b+2).factorial / q^(b+2)), by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have h1 := exp_neg_le (mul_pos hq (Real.rpow_pos_of_pos hr0 (A/2))) (b+2)
  have h2 : r^((b:ℝ)/2) * ((r^(A/2))^(b+2))⁻¹ ≤ r⁻¹ := by
    rw [← Real.rpow_natCast (r^(A/2)), ← Real.rpow_mul hr0.le, ← Real.rpow_neg hr0.le,
      ← Real.rpow_add hr0, ← Real.rpow_neg_one r]
    refine Real.rpow_le_rpow_of_exponent_le hr ?_
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  rw [sqrt_power hr0.le]
  calc _ ≤ √(2^b) * r^((b:ℝ)/2) * ((b+2).factorial / (q * r^(A/2))^(b+2)) := by
        gcongr
    _ = √(2^b) * ((b+2).factorial / q^(b+2)) * (r^((b:ℝ)/2) * ((r^(A/2))^(b+2))⁻¹) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := by gcongr

/-- The near labels of the rank `r`. -/
theorem near_term (b : ℕ) (hr : 1 ≤ r) :
    √((2*r)^b * (4*r)) * r^(-(((b:ℝ)+3)/2)) = √(2^b) * 2 * r⁻¹ := by
  have hr0 : 0 < r := by linarith
  have h1 : √(4*r) = 2 * r^((1:ℝ)/2) := by
    rw [Real.sqrt_mul (by norm_num), ← Real.sqrt_eq_rpow]
    congr 1
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by positivity), sqrt_power hr0.le, h1, ← Real.rpow_neg_one r]
  have h2 : r^((b:ℝ)/2) * r^((1:ℝ)/2) * r^(-(((b:ℝ)+3)/2)) = r^(-1:ℝ) := by
    rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
    congr 1
    ring
  linear_combination (√(2^b) * 2) * h2

theorem sum_inverse_le {r₀ : ℕ} (h : 0 < r₀) (m : ℕ) :
    ∑ i ∈ range m, (((r₀*2^i : ℕ) : ℝ))⁻¹ ≤ 2 := by
  have h1 : (1:ℝ) ≤ r₀ := by exact_mod_cast h
  calc _ ≤ ∑ i ∈ range m, ((1:ℝ)/2)^i := sum_le_sum fun i _ => by
        push_cast
        rw [mul_inv, one_div, inv_pow]
        exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h1)
    _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num)]
        have h2 : (0:ℝ) ≤ (1/2)^m := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        linarith

variable {V ι : Type} [Fintype V] [DecidableEq V] [NeZero b] {n : ℕ}

/-- The width of the windows for the rank `r`. -/
def width (Λ : Scale V) (r : ℕ) : ℕ := ⌈(Λ.T:ℝ) * (r:ℝ)^(-(Λ.A/2))⌉₊

omit [Fintype V] [DecidableEq V] in
theorem width_pos (Λ : Scale V) (hT : 0 < Λ.T) {r : ℕ} (hr : 0 < r) : 0 < width Λ r :=
  Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hT) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) _))

/-- The insertion of `b` slots costs the power `b / 2` of the first rank, for all orders at once,
if the restriction to windows of the relative width `r ^ (-A/2)` gains the power
`(b + 3) / 2` of `r`. -/
theorem insertion_total (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧ ∀ {V ι : Type} [Fintype V]
    [DecidableEq V] (Λ : Scale V) (𝒦 : Costing ι) {n r₀ m : ℕ}, Λ.A = A → 0 < Λ.T →
      Λ.L + b ≤ r₀ → 2*b ≤ r₀ → b + n ≤ r₀ * 2^m → ∀ (P : ∀ k, Pick b k → Prop)
        [∀ k, DecidablePred (P k)] {M : Split V b n → ι → ℝ}, Even M → ∀ {c : ℝ}, 0 ≤ c → 𝒦.le M c →
          (∀ i < m, ∀ a s δ, 𝒦.le (blocks Λ (width Λ (r₀*2^i)) a s δ M)
            (c * ((r₀*2^i : ℕ) : ℝ)^(-(((b:ℝ)+3)/2)))) →
          𝒦.le (insertion Λ P M) (D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * c)) := by
  obtain ⟨D,hD,h1⟩ := far_term hA b
  let E : ℝ := 6 * b * (√(2^b) * 2)
  have hE : 0 ≤ E := by positivity
  refine ⟨1 + 2*(D + E), by positivity, fun {V ι} _ _ Λ 𝒦 {n r₀ m} hΛ hT hL hb hm P _ {M} hM {c}
    hc h h' => ?_⟩
  have h₀ : 0 < r₀ := by have := Λ.one_le; omega
  have hr (i : ℕ) : 0 < r₀*2^i := by positivity
  have hr1 (i : ℕ) : (1:ℝ) ≤ ((r₀*2^i : ℕ) : ℝ) := by exact_mod_cast hr i
  have h2 := insertion_cost Λ 𝒦 hL hb hm (w := fun i => width Λ (r₀*2^i))
    (fun i => width_pos Λ hT (hr i)) P hM hc h (e := fun i => c * ((r₀*2^i : ℕ) : ℝ)^(-(((b:ℝ)+3)/2)))
    (fun i => by positivity) h'
  refine 𝒦.mono ?_ h2
  have hv : 0 ≤ (Λ.v^b)⁻¹ := inv_nonneg.mpr (pow_nonneg Λ.v_pos.le b)
  have h3 (i : ℕ) : √(((2*(r₀*2^i) : ℕ) : ℝ)^b) *
      Real.exp (-((width Λ (r₀*2^i) : ℝ) * (((r₀*2^i : ℕ) : ℝ)/2)^Λ.A / (2*Λ.T))) * c +
        6 * b * (√(((2*(r₀*2^i) : ℕ) : ℝ)^b * (4*(r₀*2^i) : ℕ)) *
          (c * ((r₀*2^i : ℕ) : ℝ)^(-(((b:ℝ)+3)/2)))) ≤ (D + E) * c * (((r₀*2^i : ℕ) : ℝ))⁻¹ := by
    set r : ℝ := ((r₀*2^i : ℕ) : ℝ) with hr'
    have hr2 : 1 ≤ r := hr1 i
    have hr0 : 0 < r := by linarith
    have hT' : (0:ℝ) < Λ.T := Nat.cast_pos.mpr hT
    have h4 : (1/2:ℝ)^(A+1) * r^(A/2) ≤ (width Λ (r₀*2^i) : ℝ) * (r/2)^Λ.A / (2*Λ.T) := by
      have h5 : (Λ.T:ℝ) * r^(-(Λ.A/2)) ≤ width Λ (r₀*2^i) := Nat.le_ceil _
      rw [le_div_iff₀ (by positivity)]
      calc (1/2:ℝ)^(A+1) * r^(A/2) * (2*Λ.T) = Λ.T * r^(-(Λ.A/2)) * (r/2)^Λ.A := by
            rw [hΛ, Real.rpow_add_one (by norm_num), Real.div_rpow hr0.le (by norm_num),
              Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
            have h6 : r^(-(A/2)) * r^A = r^(A/2) := by
              rw [← Real.rpow_add hr0]; congr 1; ring
            rw [← h6]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
    have h5 := Real.exp_le_exp.mpr (neg_le_neg h4)
    have h6 := h1 r hr2
    have h7 := near_term b hr2
    push_cast at hr' ⊢
    rw [← hr']
    calc _ ≤ √((2*r)^b) * Real.exp (-((1/2)^(A+1) * r^(A/2))) * c +
          6 * b * c * (√((2*r)^b * (4*r)) * r^(-(((b:ℝ)+3)/2))) := by
            refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5
              (Real.sqrt_nonneg _)) hc) (le_of_eq (by ring))
      _ ≤ D * r⁻¹ * c + 6 * b * c * (√(2^b) * 2 * r⁻¹) := by
            rw [h7]
            exact add_le_add (mul_le_mul_of_nonneg_right h6 hc) le_rfl
      _ = _ := by simp only [E]; ring
  have h4 : ∑ i ∈ range m, (D + E) * c * (((r₀*2^i : ℕ) : ℝ))⁻¹ ≤ (D + E) * c * 2 := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inverse_le h₀ m) (by positivity)
  have h5 : 1 ≤ √((r₀:ℝ)^b) := by
    rw [Real.one_le_sqrt]
    exact one_le_pow₀ (by exact_mod_cast h₀)
  have h6 := (sum_le_sum fun i (_ : i ∈ range m) => h3 i).trans h4
  have h7 : (D + E) * c * 2 ≤ 2*(D+E) * (√((r₀:ℝ)^b) * c) := by
    have h8 : c ≤ √((r₀:ℝ)^b) * c := le_mul_of_one_le_left hc h5
    calc _ = 2*(D+E) * c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
  calc _ ≤ (Λ.v^b)⁻¹ * (√((r₀:ℝ)^b) * c + 2*(D+E) * (√((r₀:ℝ)^b) * c)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (h6.trans h7)) hv
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
