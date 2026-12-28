module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Mesh
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Trace
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump

/-! If the separated observations agree without imposing equal probe
variances, the two-point ambiguity has a common trace coefficient. In
particular, its value on any Schwartz probe is proportional to its value
on a fixed nonzero probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Critical.Rotation (productTest productTest_apply moment_product)
open Separate (FromMesh read)
open scoped Topology

variable {μ η : FieldLaw 2} {M N : MomentFamily 2}

private theorem trace_agreement (hm : RepresentsMoments μ M) (hn : RepresentsMoments η N)
    (hm' : FromMesh M) (hn' : FromMesh N) (he : ∀ i, read i μ = read i η)
    (g : Test 2 2) (hg : HasCompactSupport ⇑g) (hz : (∫ x, pairTrace g x) = 0) :
    M 2 (fun _ => 0) g = N 2 (fun _ => 0) g := by
  have ht := (hm'.trace_zero (fun _ => 0) hg hz).sub (hn'.trace_zero (fun _ => 0) hg hz)
  rw [sub_zero] at ht
  refine Separate.eq_of_exterior _ 0 1 g (fun s => ?_) ht
  have hsub := pairCut_exterior_subset s 0 1 g
  apply Separate.off hm hn he _ _ _ (hg.of_isClosed_subset (isClosed_tsupport _) hsub)
  rw [Set.disjoint_left]
  rintro x hx ⟨i, j, hij, h⟩
  have hne := pairCut_exterior_ne s 0 1 g hx
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact hne h
  · exact hne h.symm
  · exact hij rfl

private theorem trace_value (q : RealTest) :
    Separate.traceIntegral (productTest fun _ : Fin 2 => q) = ((∫ x, q x ^ 2 : ℝ) : ℂ) := by
  simp only [Separate.traceIntegral_apply, pairTrace, productTest_apply, Fin.prod_const,
    integral_complex_ofReal]

theorem probe_square_ne_zero {p : RealTest} (hp : p ≠ 0) : (∫ x, p x ^ 2) ≠ 0 := by
  have h := Separate.trace_product_ne hp
  rwa [trace_value, Ne, Complex.ofReal_eq_zero] at h

theorem variance_trace (hm : RepresentsMoments μ M) (hn : RepresentsMoments η N)
    (hm' : FromMesh M) (hn' : FromMesh N) (he : ∀ i, read i μ = read i η)
    (p q : RealTest) :
    (∫ x, p x ^ 2) * (variance μ q - variance η q) =
      (∫ x, q x ^ 2) * (variance μ p - variance η p) := by
  let D := M 2 (fun _ => 0) - N 2 (fun _ => 0)
  have hd (u : RealTest) : D (productTest fun _ : Fin 2 => u) =
      ((variance μ u - variance η u : ℝ) : ℂ) := by
    simp only [D, sub_apply, moment_product hm, moment_product hn, variance,
      FirstZero.Ball.RealWord, Complex.ofReal_sub]
    rfl
  have h := Separate.trace_identity D
    (fun g hg hz => sub_eq_zero.mpr (trace_agreement hm hn hm' hn' he g hg hz))
    (productTest fun _ : Fin 2 => q) (productTest fun _ : Fin 2 => p)
  apply Complex.ofReal_injective
  simpa only [trace_value, hd, Complex.ofReal_mul] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
