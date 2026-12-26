module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Bridge
import Mathlib.Tactic

/-! The diagonal of one period is a rescaled Gaussian density with a larger variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] {u v t : ℝ}

def spread (t : ℝ) : ℝ := (1 + t) / (1 - t)

theorem spread_pos (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < spread t :=
  div_pos (add_pos zero_lt_one ht.1) (sub_pos.mpr ht.2)

theorem scale_spread (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - t) ^ 2 * spread t = 1 - t ^ 2 := by
  rw [spread, sq, mul_assoc, mul_div_cancel₀ _ (sub_pos.mpr ht.2).ne']
  ring

theorem scalar_diagonal (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    phi (1 - t ^ 2) (t * x) x = (1 - t)⁻¹ * phi (spread t) 0 x := by
  have h : 0 < 1 - t := sub_pos.mpr ht.2
  have ha : amp (1 - t ^ 2) = (1 - t)⁻¹ * amp (spread t) := by
    rw [amp, amp, ← scale_spread ht,
      show 2 * Real.pi * ((1 - t) ^ 2 * spread t) =
        (1 - t) ^ 2 * (2 * Real.pi * spread t) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le, mul_inv]
  have hq : quadratic (1 - t ^ 2) (t * x) x = quadratic (spread t) 0 x := by
    rw [quadratic, quadratic, ← scale_spread ht]
    field_simp [h.ne', (spread_pos ht).ne']
    ring
  rw [phi_eq (var_pos ht), phi_eq (spread_pos ht), ha, hq, mul_assoc]

theorem diagonal_density (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : I → ℝ) :
    pdf 1 0 x * D t x x = trace I t * pdf (spread t) 0 x := by
  rw [pdf_mul_D, trace, ← inv_pow, ← Finset.card_univ, ← prod_const, pdf, pdf,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => scalar_diagonal ht (x i)

theorem diagonal (ht : t ∈ Set.Ioo (0 : ℝ) 1) (I : Type) [Fintype I] :
    (∫ x, D t x x ∂ν I) = trace I t := by
  rw [(stationary I).integral]
  simp only [diagonal_density ht]
  rw [integral_const_mul, pdf_integral (spread_pos ht), mul_one]

theorem joint_density (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (x y : I → ℝ) : pdf 1 0 x * (pdf 1 0 y * joint u v (x,y)) =
      pdf (variance u v) 0 x * pdf (bridge u v) (slope u v • x) y := by
  have hc : (fun i => center u v (x i) (x i)) = slope u v • x :=
    funext fun i => center_same hu hv (x i)
  simp only [joint, ← mul_div_assoc, bridge_density hu hv, hc]
  rw [← mul_assoc, diagonal_density (mul_mem hu hv), mul_assoc,
    mul_div_cancel_left₀ _ (trace_pos I (mul_mem hu hv)).ne']
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
