module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Plane
import Mathlib.Tactic.FieldSimp

/-! The normalization by the product of two pair distances cancels
the four inversion weights exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Mobius

open Finset

/-- Product of the distances within the two ordered pairs. -/
def paired (q : Fin 4 → ℂ) : ℝ := ‖q 0 - q 1‖ * ‖q 2 - q 3‖

theorem paired_frame (ξ : ℂ) : paired (frame ξ) = 4 * ‖ξ‖ := by
  change ‖-ξ - ξ‖ * ‖(1 : ℂ) - -1‖ = _
  rw [show -ξ - ξ = -(2 * ξ) by ring, norm_neg, norm_mul, Complex.norm_two,
    show (1 : ℂ) - -1 = 2 by norm_num, Complex.norm_two]
  ring

theorem paired_swap (ξ : ℂ) : paired (frame ξ ∘ swap) = ‖1 - ξ‖ ^ 2 := by
  change ‖1 - ξ‖ * ‖-ξ - -1‖ = _
  rw [neg_sub_neg, sq]

private theorem pair_change (a b : ℂ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖(b + a / z) - (b + a / w)‖ = ‖a‖ * ‖z - w‖ / (‖z‖ * ‖w‖) := by
  rw [show (b + a / z) - (b + a / w) = a * (w - z) / (z * w) by field_simp; ring,
    norm_div, norm_mul, norm_mul, norm_sub_rev]

private theorem paired_change (a b x : ℂ) (q : Fin 4 → ℂ) (hn : ∀ i, q i + x ≠ 0) :
    paired (fun i => b + a / (q i + x)) = ‖a‖ ^ 2 * paired q / (∏ i, ‖q i + x‖) := by
  simp only [paired, pair_change a b (hn _) (hn _), add_sub_add_right_eq_sub, Fin.prod_univ_four]
  rw [div_mul_div_comm]
  congr 1 <;> ring

/-- Transport a labelled real four-point kernel through a translated
inversion with a complex multiplier. The input labels are unchanged. -/
theorem normalized {P : Stress.Four} {Δ : ℝ} (hc : Stress.ConformalFour P Δ)
    (l : Fin 4 → Fin 2) {q : Fin 4 → ℂ} (hi : Function.Injective q)
    {x : ℂ} (hn : ∀ i, q i + x ≠ 0) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    paired (fun i => b + a / (q i + x)) ^ (2 * Δ) *
      P l (fun i => point (b + a / (q i + x))) =
    paired q ^ (2 * Δ) * P l (point ∘ q) := by
  have hi' : Function.Injective (fun i => q i + x) :=
    fun _ _ he => hi (add_right_cancel he)
  have hp : 0 ≤ paired q := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hprod : 0 < ∏ i, ‖q i + x‖ :=
    Finset.prod_pos fun i _ => norm_pos_iff.mpr (hn i)
  have hA := norm_pos_iff.mpr ha
  have hs : ‖a‖ ^ (-4 * Δ) = ((‖a‖ ^ 2) ^ (2 * Δ))⁻¹ := by
    rw [← Real.rpow_natCast_mul hA.le, ← Real.rpow_neg hA.le]
    push_cast
    congr 1
    ring
  have hd := Real.rpow_pos_of_pos hprod (2 * Δ)
  have hw := Real.rpow_pos_of_pos (sq_pos_of_pos hA) (2 * Δ)
  rw [paired_change a b x q hn, kernel_reciprocal hc l hi' hn ha, hs,
    Real.div_rpow (mul_nonneg (sq_nonneg _) hp) hprod.le, Real.mul_rpow (sq_nonneg _) hp,
    Real.finsetProd_rpow univ (fun i => ‖q i + x‖) (fun _ _ => norm_nonneg _)]
  change _ * (_ * (_ * P l (fun i => point (q i + x)))) = _
  rw [kernel_translation hc l hi]
  have cancel (A D : ℝ) (hA : 0 < A) (hD : 0 < D) (X Y : ℝ) :
      A * X / D * (A⁻¹ * (D * Y)) = X * Y := by field_simp
  exact cancel _ _ hw hd _ _

/-- The denominator left after exchanging the two positive positions is
the square of the distance between the first and fourth points. -/
theorem frame_transport {P : Stress.Four} {Δ : ℝ} (hc : Stress.ConformalFour P Δ)
    (l : Fin 4 → Fin 2) {x : ℂ} (hx : Interior x) :
    (4 * ‖target x ^ 2‖) ^ (2 * Δ) * P l (point ∘ frame (target x ^ 2)) =
      (‖1 - x ^ 2‖ ^ 2) ^ (2 * Δ) * P l (point ∘ frame (x ^ 2) ∘ swap) := by
  have hn : 2 * x * target x ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hx.1) hx.target_ne
  have h := normalized hc l (hx.square.frame_injective.comp swap.injective)
    (fun i => hx.poles (swap i)) hn (-target x)
  change paired (fun i => move x (frame (x ^ 2) (swap i))) ^ (2 * Δ) *
    P l (point ∘ (fun i => move x (frame (x ^ 2) (swap i)))) =
    paired (frame (x ^ 2) ∘ swap) ^ (2 * Δ) * P l (point ∘ frame (x ^ 2) ∘ swap) at h
  rw [hx.frame_move, paired_frame, paired_swap] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Mobius
