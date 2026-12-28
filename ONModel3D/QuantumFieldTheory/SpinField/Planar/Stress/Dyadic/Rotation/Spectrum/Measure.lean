module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Joint
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # The positive scalar measure of a vector in a compact spectral representation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


open scoped CompactlySupported

namespace Coordinate

variable {K H : Type*} [TopologicalSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


variable (ρ : C(K, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)

def realMap (f : C_c(K, ℝ)) : C(K, ℂ) :=
  ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

theorem integralSquare (f : C(K, ℂ)) :
    ⟪v, ρ (star f * f) v⟫_ℂ = ⟪ρ f v, ρ f v⟫_ℂ := by
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem realMap_positive (f : C_c(K, ℝ)) (hf : 0 ≤ f) :
    0 ≤ (⟪v, ρ (realMap f) v⟫_ℂ).re := by
  let g : C(K, ℂ) := ⟨fun z => (Real.sqrt (f z) : ℂ),
    Complex.continuous_ofReal.comp f.continuous.sqrt⟩
  have he : realMap f = star g * g := by
    apply ContinuousMap.ext
    intro z
    change (f z : ℂ) = conj (Real.sqrt (f z) : ℂ) * (Real.sqrt (f z) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hf z)]
  rw [he, integralSquare]
  exact (sq_nonneg _).trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

def expect : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ {
    toFun f := (⟪v, ρ (realMap f) v⟫_ℂ).re
    map_add' f g := by
      have he : realMap (f + g) = realMap f + realMap g := by
        ext z
        simp [realMap]
      rw [he, map_add, add_apply, inner_add_right, Complex.add_re]
    map_smul' c f := by
      have he : realMap (c • f) = (c : ℂ) • realMap f := by
        apply ContinuousMap.ext
        intro z
        change ((c * f z : ℝ) : ℂ) = (c : ℂ) * (f z : ℂ)
        rw [Complex.ofReal_mul]
      rw [he, map_smul, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
      rfl
  } (realMap_positive ρ v)

variable [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

def law : Measure K := RealRMK.rieszMeasure (expect ρ v)

instance finite : IsFiniteMeasure (law ρ v) := by unfold law; infer_instance

theorem integral_real (f : C_c(K, ℝ)) :
    (∫ z, realMap f z ∂law ρ v) = ⟪v, ρ (realMap f) v⟫_ℂ := by
  have hs : star (realMap f) = realMap f :=
    ContinuousMap.ext fun _ => Complex.conj_ofReal _
  have he : conj ⟪v, ρ (realMap f) v⟫_ℂ = ⟪v, ρ (realMap f) v⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, hs]
  have hu := Complex.conj_eq_iff_re.mp he
  change (∫ z, (f z : ℂ) ∂RealRMK.rieszMeasure (expect ρ v)) = _
  rw [integral_complex_ofReal, RealRMK.integral_rieszMeasure]
  exact hu

theorem integral (f : C(K, ℂ)) : (∫ z, f z ∂law ρ v) = ⟪v, ρ f v⟫_ℂ := by
  let g : C_c(K, ℝ) :=
    ⟨⟨fun z => (f z).re, Complex.continuous_re.comp f.continuous⟩, .of_compactSpace _⟩
  let h : C_c(K, ℝ) :=
    ⟨⟨fun z => (f z).im, Complex.continuous_im.comp f.continuous⟩, .of_compactSpace _⟩
  have he : f = realMap g + Complex.I • realMap h := by
    apply ContinuousMap.ext
    intro z
    change f z = ((f z).re : ℂ) + Complex.I * ((f z).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have hi (p : C(K, ℂ)) : Integrable p (law ρ v) :=
    p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [he, map_add, map_smul, add_apply, smul_apply, inner_add_right,
    inner_smul_right, ← integral_real, ← integral_real]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_add (hi _) ((hi _).const_mul _), integral_const_mul]

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
