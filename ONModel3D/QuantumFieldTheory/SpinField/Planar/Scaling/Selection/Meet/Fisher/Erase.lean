module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Fresh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform comparison for a fixed erased set. The comparison
may grow with that set, while the observed outer box is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Finset
open scoped Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p : I → Law A) (r : Law A) (J : Finset I) (g : (I → A) → ℝ)
    {κ : ℝ} {N : ℕ}

theorem fresh_bound (hκ : 0 < κ) (hu : κ ≤ 1) (hf : ∀ i a, κ ≤ (p i).mass a)
    (hJ : J.card ≤ N) :
    (Law.array p).mean (fun y => fresh r J g y ^ 2) ≤
      (κ ^ N)⁻¹ * (Law.array p).mean (fun y => g y ^ 2) := by
  refine ((Law.array p).mean_mono (fresh_square r J g)).trans ?_
  rw [fresh_mean,le_inv_mul_iff₀ (by positivity),Law.mean,mul_sum,Law.mean]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ.le hu hJ)
    ((Law.array _).positive _).le).trans (patch_mass p r J hκ hf y)

theorem erase_bound (hκ : 0 < κ) (hu : κ ≤ 1) (hf : ∀ i a, κ ≤ (p i).mass a)
    (hJ : J.card ≤ N) (u : ℝ) :
    (Law.array p).mean (fun y => (g y - fresh r J g y)^2) ≤
      (2 + 2 * (κ ^ N)⁻¹) * (Law.array p).mean (fun y => (u - g y)^2) := by
  let t := fun y => u - g y
  have he (y : I → A) : fresh r J t y = u - fresh r J g y := by
    unfold t fresh
    rw [Law.mean_sub,Law.mean_const]
  have hb := (Law.array p).mean_mono (f := fun y => (g y - fresh r J g y)^2)
    (g := fun y => 2 * t y ^ 2 + 2 * fresh r J t y ^ 2) fun y => by
      rw [he]
      unfold t
      linarith only [sq_nonneg (2*u - g y - fresh r J g y)]
  rw [Law.mean_add,Law.mean_const_mul,Law.mean_const_mul] at hb
  dsimp only [t] at hb
  linarith only [hb,fresh_bound p r J (fun y => u-g y) hκ hu hf hJ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
