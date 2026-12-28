module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Start.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Start.Closure

/-!
# Starting both calibrations from magnetic measurements

The input contains the given magnetic scaling limit, its measured
shear constant and a four-spin angular estimate. The antipodal
normalizations are established before choosing any mixed kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

namespace Start
open Geometry Inversion Matrix ScalarStressKernel
open StressTensor.Primary (move)


private theorem ray_frame (c : Part) :
    let v := rayPoint c
    let u := (radius v)⁻¹ • v
    let q := contraction (polarization c) (vecMulVec u u)
    ∃ Q : Tensor, Q.transpose * Q = 1 ∧ Q *ᵥ v = radius v • rayPoint .diagonal ∧
      Q * polarization c * Q.transpose = q • polarization .diagonal := by
  dsimp only
  rw [polarization_ray]
  cases c with
  | diagonal =>
    have hr : radius (rayPoint .diagonal) = 1 := by
      norm_num [radius, rayPoint, ray, Fin.sum_univ_succ]
    exact ⟨1, by simp, by simp [hr], by simp⟩
  | shear =>
    have hr : rayPoint .shear = Real.sqrt 2 • unitDiagonal true := by
      rw [unitDiagonal, smul_inv_smul₀ (by positivity : Real.sqrt 2 ≠ 0)]
      ext i
      fin_cases i <;> norm_num [rayPoint, ray, direction]
    refine ⟨axisFrame true, axisFrame_orthogonal true, ?_, ?_⟩
    · rw [hr, mulVec_smul, axisFrame_diagonal, radius_smul (by positivity),
        Shear.unit_radius, mul_one]
    · simpa [direction] using axisFrame_shear true

private theorem normalize {r q : ℝ} (hd : 0 < Δ) (hr : 0 < r) (hq : 0 < q) :
    -(Real.pi * r ^ 3 / (3 * Δ * q)) *
      ((-(3 * Δ) / (8 * Real.pi) * 2 ^ (3 - 2 * Δ) * q * (r ^ (-2 * Δ) / r ^ 3)) /
        (2 * r) ^ (-2 * Δ)) = 1 := by
  rw [Real.mul_rpow (by norm_num) hr.le, show (3 : ℝ) - 2 * Δ = 3 + -2 * Δ by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h₂ := Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) (-2 * Δ)
  have hr' := Real.rpow_pos_of_pos hr (-2 * Δ)
  norm_num
  field_simp

/-- Both responses have the same limit at every positive exterior radius. -/
theorem scaled_response_of_four (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (ha : HighModes K) (c : Part) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r => -(t ^ 3 * probePrefactor Δ c) *
      (pole (magneticExtension K) Δ B (t • rayPoint c) (polarization c) r /
        K 2 ![0, 0] ![t • rayPoint c, -(t • rayPoint c)])) (𝓝[>] 0) (𝓝 1) := by
  have hp : Shear.Subpower (shearSquare (K 4) Δ) :=
    .of_bound (hb.norm.eventually_le_const (lt_add_one ‖B‖))
  have hg := magneticExtension_conformal hν hS h
  have he : Sum.inl (β := Tensor) ∘ ![(0 : Fin 2), 0] = ![.inl 0, .inl 0] := by
    funext i
    fin_cases i <;> rfl
  have hax : AngularAt (axisPair (magneticExtension K) Δ) 0 := by
    unfold axisPair
    rw [← he]
    exact magnetic_angular hν hS h hp ha _ (rayPoint_triple_injective .diagonal)
  obtain ⟨s, N, hn⟩ := hax
  obtain ⟨Q, hQ, hv, hf⟩ := ray_frame c
  have hr := radius_pos (rayPoint_ne_zero c)
  have hz : t • rayPoint c ≠ 0 := smul_ne_zero ht.ne' (rayPoint_ne_zero c)
  have hm : Q *ᵥ (t • rayPoint c) = (t * radius (rayPoint c)) • rayPoint .diagonal := by
    rw [mulVec_smul, hv, smul_smul]
  have hpole := pole_limit hg hn hz (polarization_symm c) hQ (mul_pos ht hr) hm hf B
  rw [diagonal_measurement h hg hn hB hb] at hpole
  let v := rayPoint c
  let u := (radius v)⁻¹ • v
  let q := contraction (polarization c) (vecMulVec u u)
  have hu := (hpole.div_const (K 2 ![0, 0] ![t • v, -(t • v)])).const_mul
    (-(t ^ 3 * probePrefactor Δ c))
  have hval : K 2 ![0, 0] ![t • v, -(t • v)] = (2 * (t * radius v)) ^ (-2 * Δ) := by
    rw [← radius_smul ht.le]
    exact unitTwoPoint_antipodal hz h.normalization 0
  have he : -(t ^ 3 * probePrefactor Δ c) *
      ((-(3 * Δ) / (8 * Real.pi) * 2 ^ (3 - 2 * Δ) * q *
        ((t * radius v) ^ (-2 * Δ) / (t * radius v) ^ 3)) /
        K 2 ![0, 0] ![t • v, -(t • v)]) = 1 := by
    rw [hval, show t ^ 3 * probePrefactor Δ c =
        Real.pi * (t * radius v) ^ 3 / (3 * Δ * q) by
      unfold probePrefactor
      dsimp [q, u, v]
      ring]
    exact normalize (one_half_pos.trans h.lower) (mul_pos ht hr) (polarization_ray_pos c)
  rw [he] at hu
  exact hu

/-- The measured shear determines the two initial responses. -/
theorem response_of_four (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (ha : HighModes K) (c : Part) :
    Tendsto (response (magneticExtension K) K Δ B c) (𝓝[>] 0) (𝓝 1) := by
  have hr := scaled_response_of_four hν hS h hB hb ha c one_pos
  simp only [one_pow, one_mul, one_smul] at hr
  exact hr

end Start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
