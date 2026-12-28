module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Tensor
import Mathlib.Tactic.Linarith

/-! The primary unitarity bound on a bounded energy interval. Positivity
of the divergence norm gives the bound for each fixed set of free
indices. At saturation each divergence vanishes separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Tensor

open QFTInfra.CFT
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A : ConformalAction 2 V} {n : ℕ} (T : Tensor A n)

theorem norm_divergence (h : Relations A) (hp : T.Primary) (I : Fin n → Fin 3) :
    ‖T.divergence I‖ ^ 2 = 2 * ∑ i, ((⟪T.entry i I, A.D (T.entry i I)⟫_ℂ).re -
      ((n:ℝ)+2) * ‖T.entry i I‖ ^ 2) := by
  have he : ‖T.divergence I‖ ^ 2 = (⟪T.divergence I, T.divergence I⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hs : ⟪T.divergence I, T.divergence I⟫_ℂ =
      ∑ i, ⟪A.P i (T.entry i I), T.divergence I⟫_ℂ :=
    sum_inner _ _ _
  rw [he, hs, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.adjoint, T.lower_divergence h hp, inner_smul_right, inner_sub_right,
    ← Nat.cast_smul_eq_nsmul ℂ, inner_smul_right]
  have hx : ⟪T.entry i I, T.entry i I⟫_ℂ = ((‖T.entry i I‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hx]
  simp [Complex.mul_re, -Complex.ofReal_pow]

theorem divergence_le (h : Relations A) (hp : T.Primary) {b : ℝ}
    (hb : ∀ i I, (⟪T.entry i I, A.D (T.entry i I)⟫_ℂ).re ≤ b * ‖T.entry i I‖ ^ 2)
    (I : Fin n → Fin 3) :
    ‖T.divergence I‖ ^ 2 ≤ 2 * ((b - ((n:ℝ)+2)) * ∑ i, ‖T.entry i I‖ ^ 2) := by
  rw [T.norm_divergence h hp, Finset.mul_sum (a := b - ((n:ℝ)+2))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) zero_le_two
  rw [sub_mul]
  exact sub_le_sub (hb i I) le_rfl

theorem energy (h : Relations A) (hp : T.Primary) {b : ℝ}
    (hb : ∀ i I, (⟪T.entry i I, A.D (T.entry i I)⟫_ℂ).re ≤ b * ‖T.entry i I‖ ^ 2)
    (hn : ∃ i I, T.entry i I ≠ 0) : (n:ℝ)+2 ≤ b := by
  obtain ⟨i,I,hi⟩ := hn
  have hs : 0 < ∑ k, ‖T.entry k I‖ ^ 2 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (f := fun k => ‖T.entry k I‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (T.divergence_le h hp hb I)) zero_lt_two) hs)

theorem divergence_zero (h : Relations A) (hp : T.Primary)
    (hb : ∀ i I, (⟪T.entry i I, A.D (T.entry i I)⟫_ℂ).re ≤ ((n:ℝ)+2) * ‖T.entry i I‖ ^ 2)
    (I : Fin n → Fin 3) : T.divergence I = 0 := by
  have hu := T.divergence_le h hp hb I
  rw [sub_self, zero_mul, mul_zero] at hu
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Tensor
