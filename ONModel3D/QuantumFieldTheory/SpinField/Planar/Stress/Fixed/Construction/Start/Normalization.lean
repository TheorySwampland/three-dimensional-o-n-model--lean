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

/-- The measured shear determines the two initial responses. -/
theorem response_of_four (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (ha : HighModes K) (c : Part) :
    Tendsto (response (magneticExtension K) K Δ B c) (𝓝[>] 0) (𝓝 1) := by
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
  have ht := pole_limit hg hn (rayPoint_ne_zero c) (polarization_symm c) hQ hr hv hf B
  rw [diagonal_measurement h hg hn hB hb] at ht
  have hu := (ht.div_const (K 2 ![0, 0] ![rayPoint c, -rayPoint c])).const_mul
    (-(probePrefactor Δ c))
  have hval : K 2 ![0, 0] ![rayPoint c, -rayPoint c] = (2 * radius (rayPoint c)) ^ (-2 * Δ) :=
    unitTwoPoint_antipodal (rayPoint_ne_zero c) h.normalization 0
  let v := rayPoint c
  let u := (radius v)⁻¹ • v
  let q := contraction (polarization c) (vecMulVec u u)
  have he : -probePrefactor Δ c *
      ((-(3 * Δ) / (8 * Real.pi) * 2 ^ (3 - 2 * Δ) * q *
        (radius v ^ (-2 * Δ) / radius v ^ 3)) / K 2 ![0, 0] ![rayPoint c, -rayPoint c]) = 1 := by
    rw [hval]
    exact normalize (one_half_pos.trans h.lower) hr (polarization_ray_pos c)
  rw [he] at hu
  exact hu

end Start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
