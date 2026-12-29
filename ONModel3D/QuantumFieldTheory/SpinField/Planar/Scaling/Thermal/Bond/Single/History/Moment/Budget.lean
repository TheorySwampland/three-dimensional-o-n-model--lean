module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the grid before selecting a moment. The three-dimensional
cell count makes the factor larger than one for every exponent below
three. A sufficiently high moment then absorbs both mixed terms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Odd (width count count_pos count_eq)

structure Allowance (d q : ℕ) (ρ C K U δ : ℝ) : Prop where
  base : K^(q+1) ≤ U
  small : 0 < δ
  order : 12 ≤ q+1
  contract : count d * (C * U) +
    (q+1:ℝ) * (count d)^q * (count d * (count d * (C^2 * ((δ*U + (δ⁻¹)^q) * (C*K))))) ≤
      (factor d ρ)^(q+1) * U

variable {ρ C K : ℝ}

theorem gain (hρ : ρ < 3) : ∃ d : ℕ, 1 < factor d ρ := by
  let t := 3 - ρ
  have ht : 0 < t := sub_pos.mpr hρ
  have h₆₄ : 0 < (64:ℝ)^ρ := by positivity
  obtain ⟨d,hd⟩ := exists_nat_gt (((64:ℝ)^ρ) ^ t⁻¹)
  let m := 2 * (d:ℝ) + 1
  have hm : 0 < m := by unfold m; positivity
  have hw : (width d:ℝ) = 64 * m := by unfold width m; push_cast; rfl
  have h₁ : (64:ℝ)^ρ < m^t := (Real.rpow_inv_lt_iff_of_pos h₆₄.le hm.le ht).mp
    (hd.trans_le (by unfold m; linarith only [Nat.cast_nonneg (α := ℝ) d]))
  refine ⟨d,?_⟩
  rw [factor,hw,one_lt_div (Real.rpow_pos_of_pos (by positivity) _),
    Real.mul_rpow (by norm_num) hm.le]
  refine (mul_lt_mul_of_pos_right h₁ (Real.rpow_pos_of_pos hm ρ)).trans_eq ?_
  rw [← Real.rpow_add hm,show t+ρ = ((3:ℕ):ℝ) by unfold t; norm_num,
    Real.rpow_natCast,count_eq]

theorem allowance (hC : 0 < C) (hρ : ρ < 3) (hK : 0 < K) :
    ∃ d q U δ, Allowance d q ρ C K U δ := by
  obtain ⟨d,hd⟩ := gain hρ
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (count d*C + 2) hd
  let q := n + 11
  have hq : 12 ≤ q + 1 := by unfold q; omega
  have hg : count d*C + 2 ≤ factor d ρ ^ (q+1) :=
    hn.le.trans (pow_le_pow_right₀ hd.le (by unfold q; omega))
  let W := (q+1:ℝ)*(count d)^q*(count d*(count d*(C^2*(C*K))))
  have hN := count_pos d
  have hw : 0 < W := by unfold W; positivity
  let δ := W⁻¹
  have hδ : 0 < δ := inv_pos.mpr hw
  let U := K^(q+1) + W*(δ⁻¹)^q
  have hu : 0 ≤ U := by unfold U; positivity
  refine ⟨d,q,U,δ,le_add_of_nonneg_right (by positivity),hδ,hq,?_⟩
  have hd' : W * δ = 1 := mul_inv_cancel₀ hw.ne'
  have hh : W * (δ⁻¹)^q ≤ U := le_add_of_nonneg_left (by positivity)
  have he : (q+1:ℝ) * (count d)^q *
      (count d * (count d * (C^2 * ((δ*U + (δ⁻¹)^q) * (C*K))))) =
      W * δ * U + W * (δ⁻¹)^q := by unfold W; ring
  rw [he,hd',one_mul]
  linarith only [hh,mul_le_mul_of_nonneg_right hg hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
