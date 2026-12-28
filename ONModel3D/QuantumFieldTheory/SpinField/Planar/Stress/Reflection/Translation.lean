module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Product

/-! # Translating all mixed reference readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

namespace Mirror

/-- Translation at a common displacement, without a change of labels. -/
def Translates (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n), Function.Injective x →
    ∀ b : Point 2, G n l (fun i => x i + b) = G n l x

/-- Only the inversion clause of the conformal transformation law. -/
def Inverts (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n), Function.Injective x →
    (∀ i, x i ≠ 0) →
      G n (fun i => transform (QFTInfra.CFT.reflection (x i)) (l i)) (inversion ∘ x) =
        (∏ i, radius (x i) ^ (2 * dimension (fun _ => Δ) (l i))) * G n l x

theorem word_translate {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsTranslationInvariant ν)
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (a : Spacing) (k : ℕ)
    {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) (x : Fin n → Site) (b : Site) :
    word ν Δ B z D a k (referenceSlot ∘ l) (fun i => x i + b) =
      word ν Δ B z D a k (referenceSlot ∘ l) x := by
  let f := fun σ : SpinConfiguration 2 => ∏ i,
    reading Δ B z D a k (referenceSlot (l i))
      (QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ)
  have hc : Continuous f :=
    continuous_finsetProd _ fun i _ =>
      (continuous_reading Δ B z D _ _ _).comp (continuous_pi fun y => continuous_apply (x i + y))
  have he := integral_map (hν b).aemeasurable hc.aestronglyMeasurable
  rw [(hν b).map_eq] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  refine Eventually.of_forall fun σ => Finset.prod_congr rfl fun i _ => ?_
  apply congrArg (reading Δ B z D a k (referenceSlot (l i)))
  funext y
  change σ (x i + b + y) = σ (b + (x i + y))
  rw [add_comm (x i) b, add_assoc]

theorem position_site_add (a : Spacing) (x b : Site) :
    position a (x + b) = position a x + position a b := by
  funext i
  simp [position, mul_add]

end Mirror

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)}

/-- Lattice stationarity passes to all continuum displacements by rounding
the displacement independently of the points. -/
theorem ReferenceValue.translates (h : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) : Mirror.Translates G := by
  intro n l x hx b
  let y := fun k i => meshSite k (x i) + meshSite k b
  have hp : Tendsto (fun k => position (integerMesh k) ∘ y k) atTop
      (𝓝 (fun i => x i + b)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp only [Function.comp_apply, y, Mirror.position_site_add]
    exact (tendsto_meshSite (x i)).add (tendsto_meshSite b)
  have hi : Function.Injective (fun i => x i + b) := fun _ _ e => hx (add_right_cancel e)
  refine tendsto_nhds_unique (h n l y _ hi hp) ((h.at_mesh l hx).congr ?_)
  intro k
  exact (Mirror.word_translate (Threshold.reflected hν).1.stationary Δ B z D
    (integerMesh k) k l (meshSite k ∘ x) (meshSite k b)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
