module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The reflected norm of a whole trace ray is controlled by the
single, unaveraged divergence of the measured tensor. Its physical
unit gives one power of the spacing for every term of the ray. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Collision Filter NonGaussian Trace
open Trace.Sparse (entry align origin divergence centeredStep_formula scalar size size_smul
  size_nonneg size_sq along_divergence along_le entry_ready ray_eq shift_level cross_self
  origin_time Localized ready)
open Difference (step)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_smul shift_sum)
open Selection.Observation.Estimate.Discrete (Raw tensor vector)
open Stress.Fixed.Construction

variable {ν : State} {T : Stencil} {a : Spacing} {U : Raw}

theorem column (h : ∀ i, ⇑(T.value i 1) = tensor a U i 1) :
    divergence (entry T) = (2*a.val) • shift (origin T) (vector a U 1) := by
  simp only [divergence,entry,centeredStep_formula,h,tensor,vector,Displacement.divergence,
    Displacement.central,shift_smul,shift_sum,shift_shift,Finset.smul_sum,
    QFTInfra.LatticeMaximalCorrelation.shift_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : step 0 + step i + align T = origin T + Displacement.step i := by
    change step 0 + step i + align T = align T + step 0 + step i
    abel
  have h₂ : step 0 - step i + align T = origin T + -Displacement.step i := by
    change step 0 - step i + align T = align T + step 0 + -step i
    abel
  have h₃ : 2 * a.val * (a.val⁻¹ ^ 4 * (2:ℝ)⁻¹) = a.val⁻¹ ^ 3 := by
    have := a.property
    field_simp
  rw [h₁,h₂,← smul_sub,smul_smul,smul_smul,mul_assoc (2*a.val),h₃]

theorem ray_bound (hν : IsFreeBoundaryState betaChi ν) (T : Stencil) (R k : ℕ) :
    (T.mirror ν R).trace.square (2*k) ≤
      ((3*R:ℝ) * size ν k (divergence (entry T)))^2 := by
  have hx : Localized (shift (origin T) (T.scalar ν R)) := by
    rw [scalar]
    exact (ready T R).local_divergence.smul _
  have hm : (T.mirror ν R).trace.square (2*k) =
      size ν k (shift (origin T) (T.scalar ν R)) ^ 2 := by
    rw [size_sq hν hx,cross_self]
    change Trace.Sparse.axis.reflectedCov ν.toMeasure (2*(T.base-1) - ↑(2*k:ℕ))
      (T.scalar ν R) = _
    symm
    apply shift_level hν (T.mirror ν R).trace.regular.memLp
    rw [origin_time]
    omega
  rw [hm,scalar,ray_eq,along_divergence,size_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
    mul_assoc 3]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (size_nonneg ..))
    (mul_le_mul_of_nonneg_left (along_le hν (entry_ready T).local_divergence R k) (by norm_num)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
