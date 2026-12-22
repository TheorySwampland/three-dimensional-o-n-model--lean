module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair.Lattice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! Conjugating the spins turns each complex reading into its conjugate. Every signed word therefore has real expectation, even with repeated locations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian

open Filter MeasureTheory QFTInfra.Foundation Spatial
open StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate Topology
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {R : ℕ} {l : ι → Fin 2} {q : ι → Label} {x : ι → Site} {X : ι → Point 2}
    {α : Type*} {f : Filter α} {v : α → ℕ} {η : ℝ}

theorem conjugate (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) (σ : SpinConfiguration 2) :
    Word.read ν R q x (Critical.rotate XY.spinConjugation σ) = conj (Word.read ν R q x σ) := by
  have h : (fun z => XY.point ((Critical.rotate XY.spinConjugation σ) z)) =
      (fun z => XY.point (σ z))⁻¹ := funext fun z => XY.point_conjugation (σ z)
  rw [Word.read,Word.circle,h,map_inv,Circle.coe_inv_eq_conj,Word.read,Word.circle,
    map_div₀,Complex.conj_ofReal]

theorem imaginary (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (q : ι → Label) (x : ι → Site) :
    (∫ σ, (Word.read ν R q x σ).im ∂ν.toMeasure) = 0 := by
  have h := (Mesh.input_of_free hν).symmetric.integral_rotate XY.spinConjugation
    (Complex.continuous_im.comp (Word.continuous_read ν R q x))
  simp only [Function.comp_apply,conjugate,Complex.conj_im,integral_neg] at h
  linarith only [h]

theorem weighted (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (q : ι → Label) (x : ι → Site)
    (c : ℂ) : (∫ σ, (c * Word.read ν R q x σ).re ∂ν.toMeasure) =
      c.re * kernel ν R q x := by
  have hc := Word.continuous_read ν R q x
  have hr := (Complex.continuous_re.comp hc).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hi := (Complex.continuous_im.comp hc).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  simp only [Function.comp_def] at hr hi
  simp only [Complex.mul_re]
  rw [integral_sub (hr.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    imaginary hν,mul_zero,sub_zero,Word.kernel_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian
end
