module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Partition.Algebra
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Projection
import Mathlib.Tactic.Ring

/-! Weighted means and squared errors on a projection partition. -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry.Partition

open ContinuousLinearMap UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T A : VonNeumannAlgebra H}

local notation "Op" => H →L[ℂ] H

/-- The normalized component of a vector in a projection range. -/
def state (p : Partition T) (Ω : H) (i : p.I) : H :=
  (‖p.proj i Ω‖⁻¹ : ℝ) • p.proj i Ω

/-- Rescaling the normalized component recovers the original component. -/
theorem state_weight (p : Partition T) (Ω : H) (i : p.I) :
    ‖p.proj i Ω‖ • p.state Ω i = p.proj i Ω := by
  by_cases h : p.proj i Ω = 0
  · simp [state, h]
  · rw [state, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

theorem state_norm (p : Partition T) (Ω : H) {i : p.I} (hi : p.proj i Ω ≠ 0) :
    ‖p.state Ω i‖ = 1 := by
  rw [state, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]

/-- A block's weighted expectation equals its contribution to the original expectation. -/
theorem mean (p : Partition T) (Ω : H) (hA : A ≤ T.commutant)
    (B : p.I → Op) (hB : ∀ i, B i ∈ A) (i : p.I) :
    (‖p.proj i Ω‖ : ℂ)^2 * ⟪p.state Ω i, B i (p.state Ω i)⟫_ℂ =
      ⟪Ω, p.proj i (B i Ω)⟫_ℂ := by
  have hcomm : p.proj i (B i Ω) = B i (p.proj i Ω) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp (hA (hB i)) _ (p.mem i)) Ω
  calc
    _ = ⟪‖p.proj i Ω‖ • p.state Ω i, B i (‖p.proj i Ω‖ • p.state Ω i)⟫_ℂ := by
      simp only [← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      ring
    _ = ⟪p.proj i Ω, p.proj i (B i Ω)⟫_ℂ := by rw [state_weight, hcomm]
    _ = _ := by
      have h := (p.proj i).adjoint_inner_left (p.proj i (B i Ω)) Ω
      have hid : p.proj i (p.proj i (B i Ω)) = p.proj i (B i Ω) :=
        DFunLike.congr_fun (p.star i).isIdempotentElem.eq (B i Ω)
      simpa only [← star_eq_adjoint, (p.star i).isSelfAdjoint.star_eq, hid] using h

/-- The squared error of a projection sum is the sum of the weighted block errors. -/
theorem variance (p : Partition T) (Ω : H) (ht : T ≤ T.commutant)
    (hA : A ≤ T.commutant) {X : Op} (hX : X ∈ join A T)
    (B : p.I → Op) (hB : ∀ i, B i ∈ A) :
    ∑ i, ‖p.proj i Ω‖^2 * ‖X (p.state Ω i) - B i (p.state Ω i)‖^2 =
      ‖(∑ i, p.proj i * B i) Ω - X Ω‖^2 := by
  let Y := ∑ i, p.proj i * B i
  have hY : Y ∈ T.commutant := sum_mem (fun i _ => mul_mem (ht (p.mem i)) (hA (hB i)))
  have hXT : X ∈ T.commutant := (join_le.mpr ⟨hA, ht⟩) hX
  change _ = ‖Y Ω - X Ω‖^2
  rw [← projection_sum_norm_sq p.proj p.star p.orth p.sum (Y Ω - X Ω)]
  apply Finset.sum_congr rfl
  intro i _
  have hy : p.proj i (Y Ω) = B i (p.proj i Ω) := by
    rw [← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp hY _ (p.mem i)]
    exact DFunLike.congr_fun (sum_mul_proj hA p B hB i) Ω
  have hx : p.proj i (X Ω) = X (p.proj i Ω) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hXT _ (p.mem i)) Ω
  rw [map_sub, hy, hx, norm_sub_rev (B i (p.proj i Ω))]
  rw [← mul_pow, ← Real.norm_of_nonneg (norm_nonneg (p.proj i Ω)), ← norm_smul]
  rw [smul_sub, ← X.map_smul_of_tower, ← (B i).map_smul_of_tower, state_weight]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry.Partition
