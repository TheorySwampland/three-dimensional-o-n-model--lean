module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Slice.Definition

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Spectrum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Polarization

/-! # A polarized functional for the reflected moments including time zero -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology InnerProductSpace ComplexConjugate


variable {ν : Grid.Law} {N : Normal} {F G : Observable}

private theorem centered_functional (hν : IsFreeBoundaryState betaChi ν)
    (hF : Side ν N F) :
    ∃ P : C(UnitInterval, ℂ) →L[ℂ] ℂ, ‖P‖ ≤ N.pair ν.toMeasure 0 F F 0 ∧
      ∀ n : ℕ, P (monomial n) = (N.pair ν.toMeasure 0 F F n : ℂ) := by
  obtain ⟨A, hA, hs, he⟩ := hF
  obtain ⟨m, hm⟩ := StatisticalMechanics.Stiffness.Continuity.pair_moments N
    (Threshold.reflected hν).1 hA hs he
  refine ⟨Transfer.expectation m, ?_, ?_⟩
  · rw [← hm 0]
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
    refine (Transfer.expectation m).opNorm_le_bound (measureReal_nonneg) fun f => ?_
    change ‖∫ t, f t ∂m.toMeasure‖ ≤ _
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)
  · intro n
    change (∫ t, monomial n t ∂m.toMeasure) = _
    rw [← hm n, ← integral_complex_ofReal]
    simp only [monomial, ContinuousMap.coe_mk, Complex.ofReal_pow]

theorem row_moments (hν : IsFreeBoundaryState betaChi ν)
    (hF : Side ν N F) (hG : Side ν N G) :
    ∃ φ : C(UnitInterval, ℂ) →L[ℂ] ℂ, ‖φ‖ ≤ (row ν N F F 0 + row ν N G G 0) / 2 ∧
      ∀ n : ℕ, φ (monomial n) = (row ν N F G n : ℂ) := by
  obtain ⟨U, bU, eU⟩ := centered_functional hν ((hF.smul 1).add hG)
  obtain ⟨V, bV, eV⟩ := centered_functional hν ((hF.smul (-1)).add hG)
  obtain ⟨A, _, _, hF⟩ := hF
  obtain ⟨B, _, _, hG⟩ := hG
  let u := ∫ σ, F σ ∂ν.toMeasure
  let v := ∫ σ, G σ ∂ν.toMeasure
  let p : UnitInterval := ⟨1, zero_le_one, le_rfl⟩
  let δ : C(UnitInterval, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ p
  have hd : ‖δ‖ ≤ 1 :=
    δ.opNorm_le_bound zero_le_one (fun f => by rw [one_mul]; exact f.norm_coe_le_norm p)
  have hm := (Threshold.reflected hν).1
  have hp := N.pair_smul_add_self hm 0 hF.memLp hG.memLp
  have bound (a : ℂ) (P : C(UnitInterval, ℂ) →L[ℂ] ℂ) : ‖a • P‖ ≤ ‖a‖ * ‖P‖ := by
    refine (a • P).opNorm_le_bound (by positivity) fun f => ?_
    change ‖a * P f‖ ≤ ‖a‖ * ‖P‖ * ‖f‖
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.le_opNorm f) (norm_nonneg _)
  refine ⟨(4 : ℂ)⁻¹ • (U - V) + ((u * v : ℝ) : ℂ) • δ, ?_, ?_⟩
  · refine (norm_add_le ((4 : ℂ)⁻¹ • (U - V)) (((u * v : ℝ) : ℂ) • δ)).trans ?_
    refine (add_le_add (bound ((4 : ℂ)⁻¹) (U - V))
      (bound ((u * v : ℝ) : ℂ) δ)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_inv]
    have h₁ := (norm_sub_le U V).trans (add_le_add bU bV)
    rw [hp, hp, Transfer.pair_eq N hm hF hF, Transfer.pair_eq N hm hG hG,
      Nat.cast_zero, sub_zero] at h₁
    have h₂ : |u * v| * ‖δ‖ ≤ (u * u + v * v) / 2 := by
      refine (mul_le_of_le_one_right (abs_nonneg (u * v)) hd).trans ?_
      exact abs_le.mpr ⟨by linarith [sq_nonneg (u + v)], by linarith [sq_nonneg (u - v)]⟩
    simp only [row, Nat.cast_zero, neg_zero]
    rw [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
    unfold u v at h₂ ⊢
    linarith only [h₁, h₂]
  · intro n
    have he : δ (monomial n) = 1 := by
      change ((1 : ℝ) : ℂ) ^ n = 1
      rw [Complex.ofReal_one, one_pow]
    change (4 : ℂ)⁻¹ * (U (monomial n) - V (monomial n)) +
      ((u * v : ℝ) : ℂ) * δ (monomial n) = _
    rw [he, eU, eV, hp, hp,
      Transfer.pair_eq N hm hF hG, zero_sub]
    dsimp [u, v, row]
    push_cast
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
