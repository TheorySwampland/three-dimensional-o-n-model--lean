module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Choice of the grid spacing and two moment bounds

The growth exponent of the number of cells is three. Twice the
requested decay exponent must be smaller, so the diagonal part
contracts at a sufficiently large fixed subdivision.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


open Displacement.Odd (width count count_pos count_one count_eq)

def factor (d : ℕ) (p : ℝ) := count d / (width d:ℝ)^p

theorem width_pos (d : ℕ) : 0 < width d := lt_of_lt_of_le (by decide) (Odd.width_ge d)

theorem factor_pos (d : ℕ) (p : ℝ) : 0 < factor d p :=
  div_pos (count_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (width_pos d)) _)

theorem spacing (hC : 0 < C) (hp : p < 3/2) :
    ∃ d : ℕ, 2 * (C+1) * count d ≤ (factor d p)^2 := by
  let t := 3 - p * (2:ℕ)
  let A := 2*(C+1)*((64:ℝ)^p)^2
  have ht : 0 < t := by unfold t; push_cast; linarith
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨d,hd⟩ := exists_nat_gt (A ^ t⁻¹)
  let m := 2 * (d:ℝ) + 1
  have hm : 0 < m := by unfold m; positivity
  have he : (width d:ℝ) = 64 * m := by unfold width m; push_cast; rfl
  have h : A ≤ m^t := (Real.rpow_inv_le_iff_of_pos hA hm.le ht).mp
    (hd.le.trans (by unfold m; linarith [Nat.cast_nonneg (α := ℝ) d]))
  have hu : 2*(C+1)*((width d:ℝ)^p)^2 ≤ count d := calc
    _ = A * m^(p*(2:ℕ)) := by
      rw [Real.rpow_mul_natCast hm.le, he, Real.mul_rpow (by norm_num) hm.le]; unfold A; ring
    _ ≤ m^t * m^(p*(2:ℕ)) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hm.le _)
    _ = count d := by
      rw [← Real.rpow_add hm, show t + p*(2:ℕ) = ((3:ℕ):ℝ) by unfold t; push_cast; ring,
        Real.rpow_natCast, count_eq]
  refine ⟨d, ?_⟩
  have hd' := width_pos d
  rw [factor, div_pow, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (count_pos d).le]

structure Budget (d : ℕ) (p C K U V δ : ℝ) : Prop where
  base_two : 1 + K^12 ≤ V
  base_twelve : K^12 ≤ U
  small : 0 < δ
  second : count d * (C * V) + count d * (count d * (C^2 * (K*K))) ≤ (factor d p)^2 * V
  twelfth : count d * (C * U) +
      12 * (count d)^11 * (count d * (count d * (C^2 * ((δ*U + (δ⁻¹)^11) * (1+V))))) ≤
        (factor d p)^12 * U

private theorem choose_budget {N a : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (hC : 0 < C) (h : 2*(C+1)*N ≤ a^2) (K : ℝ) :
    ∃ U V δ : ℝ, 1 + K^12 ≤ V ∧ K^12 ≤ U ∧ 0 < δ ∧
      N * (C * V) + N * (N * (C^2 * (K*K))) ≤ a^2 * V ∧
      N * (C * U) + 12 * N^11 * (N * (N * (C^2 * ((δ*U + (δ⁻¹)^11) * (1+V))))) ≤ a^12 * U := by
  have hN' := zero_lt_one.trans_le hN
  have h₀ : 1 ≤ a := by nlinarith only [h, ha, hN, mul_pos hC hN']
  have h₁ : 2*(C+1)*N ≤ a^12 := h.trans (pow_le_pow_right₀ h₀ (by decide))
  let V := 1 + K^12 + N*C^2*K^2
  have hv : 0 < V := by unfold V; positivity
  let B := 12 * N^13 * C^2 * (1+V)
  have hB : 0 < B := by unfold B; positivity
  let δ := B⁻¹
  have hd : 0 < δ := inv_pos.mpr hB
  let U := K^12 + B*(δ⁻¹)^11
  have hu : 0 ≤ U := by unfold U; positivity
  refine ⟨U,V,δ,by unfold V; exact le_add_of_nonneg_right (by positivity),
    by unfold U; exact le_add_of_nonneg_right (by positivity),hd,?_,?_⟩
  · have hh : N*C^2*K^2 ≤ V := le_add_of_nonneg_left (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h hv.le,
      mul_le_mul_of_nonneg_left hh hN'.le, mul_nonneg (mul_nonneg hN'.le hC.le) hv.le,
      mul_nonneg hN'.le hv.le]
  · have hd' : B * δ = 1 := mul_inv_cancel₀ hB.ne'
    have hh : B*(δ⁻¹)^11 ≤ U := le_add_of_nonneg_left (by positivity)
    have hr := mul_le_mul_of_nonneg_right h₁ hu
    have he := congrArg (· * U) hd'
    have hN'' := mul_le_mul_of_nonneg_right hN hu
    unfold B at hh he
    linarith only [hh, he, hr, hN'', mul_nonneg (mul_nonneg hN'.le hC.le) hu]

theorem budget (hC : 0 < C) (hp : p < 3/2) (K : ℝ) :
    ∃ d : ℕ, ∃ U V δ : ℝ, Budget d p C K U V δ := by
  obtain ⟨d,h⟩ := spacing hC hp
  obtain ⟨U,V,δ,hV,hU,hδ,h₂,h₁₂⟩ :=
    choose_budget (count_one d) (factor_pos d p) hC h K
  exact ⟨d,U,V,δ,hV,hU,hδ,h₂,h₁₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
