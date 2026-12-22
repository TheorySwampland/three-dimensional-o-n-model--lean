module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Cumulant
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The three Wick products are absolutely convergent sums on the
same ordered tuples as the fourth moment. Reordering slots leaves
each test attached to its own lattice point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}

private theorem hasSum_pair (hF : IsLatticeField (varianceUnit ν hg) F) (b : Spacing)
    (f g : RealTest) :
    HasSum (fun x : Fin 2 → Site => sampleCoeff ν b f (x 0) * sampleCoeff ν b g (x 1) *
      ∫ σ, (σ (x 0)).val 0 * (σ (x 1)).val 0 ∂ν.toMeasure)
      (windowPair (ν.map (F b)) 0 f g) := by
  simpa only [spinMoment, mixedMoment, windowPair, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    hasSum_moment hF b (fun _ : Fin 2 => 0) ![f,g]

private theorem hasSum_pairing (hF : IsLatticeField (varianceUnit ν hg) F)
    (b : Spacing) (f : Fin 4 → RealTest) (e : Equiv.Perm (Fin 4)) :
    HasSum (fun x : Fin 4 → Site => (∏ i, sampleCoeff ν b (f i) (x i)) *
      ((∫ σ, (σ (x (e 0))).val 0 * (σ (x (e 1))).val 0 ∂ν.toMeasure) *
       (∫ σ, (σ (x (e 2))).val 0 * (σ (x (e 3))).val 0 ∂ν.toMeasure)))
      (windowPair (ν.map (F b)) 0 (f (e 0)) (f (e 1)) *
        windowPair (ν.map (F b)) 0 (f (e 2)) (f (e 3))) := by
  let E : (Fin 4 → Site) ≃ (Fin 2 → Site) × (Fin 2 → Site) :=
    (Equiv.arrowCongr e.symm (Equiv.refl Site)).trans (Fin.appendEquiv 2 2).symm
  have h₁ := hasSum_pair hF b (f (e 0)) (f (e 1))
  have h₂ := hasSum_pair hF b (f (e 2)) (f (e 3))
  have hp := h₁.mul h₂ (summable_mul_of_summable_norm h₁.summable.norm h₂.summable.norm)
  apply (E.hasSum_iff.mpr hp).congr_fun
  intro x
  rw [← Equiv.prod_comp e (fun i => sampleCoeff ν b (f i) (x i)), Fin.prod_univ_four, mul_assoc
    (sampleCoeff ν b (f (e 0)) (x (e 0)) * sampleCoeff ν b (f (e 1)) (x (e 1))),
    mul_mul_mul_comm]
  rfl

/-- Absolute multilinear expansion, with independent signed Schwartz
windows and no restriction on collisions or overlaps. -/
theorem hasSum_latticeCumulant (hF : IsLatticeField (varianceUnit ν hg) F)
    (b : Spacing) (f : Fin 4 → RealTest) :
    HasSum (fun x : Fin 4 → Site =>
      (∏ i, sampleCoeff ν b (f i) (x i)) * latticeCumulant ν x)
      (fourthCumulant (ν.map (F b)) (EuclideanSpace.single (0 : Fin 2) 1) f) := by
  have h₁ := hasSum_pairing hF b f (Equiv.refl _)
  have h₂ := hasSum_pairing hF b f (Equiv.swap 1 2)
  have h₃ := hasSum_pairing hF b f ((Equiv.swap 1 3).trans (Equiv.swap 1 2))
  have h₄ := hasSum_moment hF b (fun _ : Fin 4 => 0) f
  apply (h₄.sub ((h₁.add h₂).add h₃)).congr_fun
  intro x
  rw [latticeCumulant,wickSum,mul_sub,mul_add,mul_add]
  rfl

theorem Input.hasSum_cumulant (h : Input ν) (hF : IsNormalized ν F)
    {b : Spacing} (hb : b.val ≤ 1) (f : Fin 4 → RealTest) :
    HasSum (fun x : Fin 4 → Site =>
      (∏ i, sampleCoeff ν b (f i) (x i)) * latticeCumulant ν x)
      (fourthCumulant (ν.map (F b)) (EuclideanSpace.single (0 : Fin 2) 1) f) := by
  rw [normalized_eq hF h.normalized hb]
  exact hasSum_latticeCumulant h.lattice b f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh
end
