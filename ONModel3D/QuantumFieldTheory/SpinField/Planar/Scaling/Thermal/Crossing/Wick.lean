module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Bound
import Mathlib.Tactic.FinCases

/-! A positive combination of the three charge patterns controls the
two even channels. Its real-label coefficients are nonnegative and
give exactly one copy of each Wick pairing, including the vacuum pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Wick

open Critical Critical.Interaction NonGaussian NonGaussian.Pairing
open Mobius Collision Spectrum Finset

private def labels : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun l := (l 0, l 1, l 2, l 3)
  left_inv _ := rfl
  right_inv l := by funext i; fin_cases i <;> rfl

private theorem labels_apply (p : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    labels p = ![p.1, p.2.1, p.2.2.1, p.2.2.2] := rfl

/-- The coefficients of `S + T/2`. -/
def coefficient (l : Fin 4 → Fin 2) : ℝ :=
  (polarization alternating l + polarization reversed l + polarization pairedCharge l) / 2

set_option maxHeartbeats 1200000 in
theorem coefficient_nonneg (l : Fin 4 → Fin 2) : 0 ≤ coefficient l := by
  obtain ⟨⟨a, b, c, d⟩, rfl⟩ := labels.surjective l
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [coefficient, polarization, labels_apply, alternating, reversed, pairedCharge,
      Fin.prod_univ_four, Complex.mul_re, Complex.mul_im]

set_option maxHeartbeats 2000000 in
theorem coefficient_wick (C : Fin 4 → Fin 4 → ℝ) :
    ∑ l, coefficient l * wickSum (sameColor l C) = wickSum C := by
  rw [← Equiv.sum_comp labels]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [coefficient, polarization, labels_apply, alternating, reversed, pairedCharge, sameColor,
    wickSum, Fin.prod_univ_four, Complex.mul_re, Complex.mul_im]
  ring

theorem combine {P : Stress.Four} {Δ : ℝ} {μ : Spectrum} (h : Resolution P Δ μ)
    {ξ : ℂ} (hi : Interior ξ) :
    value μ ξ .singlet + value μ ξ .charged / 2 =
      (4 * ‖ξ‖) ^ (2 * Δ) * ∑ l, coefficient l * P l (point ∘ frame ξ) := by
  have he : value μ ξ .singlet + value μ ξ .charged / 2 =
      (pattern P Δ alternating ξ + pattern P Δ reversed ξ + pattern P Δ pairedCharge ξ) / 2 := by
    rw [h.alternate _ hi, h.reverse _ hi, h.equal _ hi]
    ring
  rw [he]
  simp only [pattern, mul_sum, ← sum_add_distrib, Finset.sum_div]
  exact sum_congr rfl fun l _ => by unfold coefficient; ring

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ} {μ : Spectrum}

/-- Same-color Wick comparison is enough. There is no need to separate
the two neutral dipole orderings, whose odd parts have opposite signs. -/
theorem bound (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hw : WordBound σ) (hu : Stress.UnitCovariance σ Δ)
    {ξ : ℂ} (hi : Interior ξ) :
    value μ ξ .singlet + value μ ξ .charged / 2 ≤
      (4 * ‖ξ‖) ^ (2 * Δ) * wickSum
        (fun i j => powerKernel Δ (point (frame ξ i)) (point (frame ξ j))) := by
  rw [combine h hi, ← coefficient_wick]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (coefficient_nonneg l)
  rw [← pairSum_four]
  refine Compact.kernel_le hm hk hw ?_ l _ (point_injective.comp hi.frame_injective)
  intro f g
  simpa only [powerKernel, ite_true] using! (hu 0 0 f g).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Wick
