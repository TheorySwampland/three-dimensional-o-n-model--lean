module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Product

/-!
# Replacing the common normalization by six face normalizations
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate.Door

theorem face_disjoint (k m : ℕ) :
    Pairwise fun p q : Fin 3 × Bool => Disjoint (face k m p.1 p.2) (face k m q.1 q.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  have hi := (mem_face.mp he).2
  have hj := (mem_face.mp hf).2
  change e.2 = i ∧ _ at hi
  change e.2 = j ∧ _ at hj
  obtain rfl : i = j := hi.1.symm.trans hj.1
  have he' := hi.2.1.symm.trans hj.2.1
  cases s <;> cases t <;> first | exact h rfl | (simp at he'; omega)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} {f : Observable}

theorem Test.integrable_mul (hf : Test r f) (ν : ProbabilityMeasure (SpinConfiguration 2))
    {X : Observable} (hc : Continuous X) :
    Integrable (fun σ => f σ * X σ) ν.toMeasure :=
  (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).bdd_mul
    hf.measurable.aestronglyMeasurable (Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.range σ).1]
      exact (hf.range σ).2)

theorem partialMean_le (hν : IsFreeBoundaryState betaChi ν) (hf : Test r f) (k m : ℕ) :
    partialMean ν k m f ≤
      ∫ σ, f σ * ∏ p : Fin 3 × Bool, factor ν (face k m p.1 p.2) σ ∂ν.toMeasure := by
  let D (p : Fin 3 × Bool) := face k m p.1 p.2
  have hd : Pairwise fun i j => Disjoint (D i) (D j) := face_disjoint _ _
  have hp : 0 < ∏ p, mass ν (D p) := Finset.prod_pos fun _ _ => mass_pos _ _
  have hc : Continuous fun σ => ∏ p, factor ν (D p) σ :=
    continuous_finsetProd _ fun _ _ => continuous_factor _ _
  refine integral_mono (hf.integrable_mul ν (continuous_factor ν (faces k m)))
    (hf.integrable_mul ν hc) fun σ => ?_
  apply mul_le_mul_of_nonneg_left _ (hf.range σ).1
  change factor ν (Finset.univ.biUnion D) σ ≤ ∏ p, factor ν (D p) σ
  simp only [factor, Finset.prod_div_distrib, prod_tilt hd]
  exact div_le_div_of_nonneg_left (tilt_pos _ _).le hp
    (prod_mass_le hν hd Finset.univ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
