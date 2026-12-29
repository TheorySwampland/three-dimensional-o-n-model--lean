module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Killing

/-! # The exact masked special conformal insertion

The centered edge samples the polynomial at the two shifted sites.
The cancellation in the bulk uses symmetry of the actual reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical MeasureTheory NonGaussian Stress.Fixed
open Selection.Observation.Estimate.Discrete

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ} {B : ℝ} {U : Raw}

theorem cutoff (a : Spacing) (χ : Site → ℝ) (v : Fin 3 → Site → ℝ)
    (l : Fin n → Fin 2) (x : Fin n → Site)
    (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hs : ∀ ω, (U ω).IsSymm)
    (hχ : (Function.support χ).Finite) :
    (∑' z, χ z * ∑ j, ∑ i, diff a i (v j) z * moment ν l x (tensor a U i j) z) =
      (∑' z, ∑ j, χ z * radial a (correction a v) j z * moment ν l x (vector a U j) z) +
        ∑' z, ∑ j, ∑ i, edge a χ (correction a v) i j z * moment ν l x (tensor a U i j) z := by
  rw [← Selection.Observation.Estimate.Discrete.cutoff a χ (correction a v) l x hν hU hχ]
  refine tsum_congr fun z => congrArg (χ z * ·) ?_
  symm
  apply contraction_correction a v z _ (moment_trace l x hν hU a z)
  intro i j
  have he : tensor a U i j = tensor a U j i := by
    funext ω
    simp only [tensor,Pi.smul_apply,(hs ω).apply j i]
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
