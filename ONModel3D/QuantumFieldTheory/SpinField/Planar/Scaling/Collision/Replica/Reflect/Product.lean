module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Product.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Product.Dense
import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel

/-! Reflection positivity for two independent copies. Composing with
the idempotent map keeps each factor of a separated approximation
supported on the required side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

open MeasureTheory StatisticalMechanics.PhaseDiagram

/-- A continuous half-space observable of a pair of configurations
satisfies the reflection inequality for the product law. -/
theorem product_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] (θ π : X → X) (hθ : Continuous θ)
    (hinv : Function.Involutive θ) (hm : MeasurePreserving θ μ μ)
    (hπ : Continuous π) (hid : ∀ x, π (π x) = π x)
    (hp : ∀ f : X → ℝ, Continuous f → f ∘ π = f → 0 ≤ ∫ x, f (θ x) * f x ∂μ)
    (F : X × X → ℝ) (hF : Continuous F) (hf : ∀ x y, F (π x,π y) = F (x,y)) :
    0 ≤ ∫ z : X × X, F (θ z.1,θ z.2) * F z ∂μ.prod μ := by
  let T : C(X × X,X × X) := ⟨fun z => (π (θ z.1),π (θ z.2)),
    ((hπ.comp hθ).comp continuous_fst).prodMk ((hπ.comp hθ).comp continuous_snd)⟩
  let P : C(X × X,X × X) := ⟨fun z => (π z.1,π z.2),
    (hπ.comp continuous_fst).prodMk (hπ.comp continuous_snd)⟩
  let L := ReflectionKernel.functional (μ.prod μ) (1 : C(X × X,ℝ)) (ContinuousMap.id _)
  let Q (A : C(X × X,ℝ)) := L (A.comp T * A.comp P)
  have hc : Continuous Q := L.continuous.comp
    ((ContinuousMap.continuous_precomp T).mul (ContinuousMap.continuous_precomp P))
  have he (A : C(X × X,ℝ)) :
      Q A = ∫ z : X × X, A (π (θ z.1),π (θ z.2)) * A (π z.1,π z.2) ∂μ.prod μ := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    exact one_mul _
  refine (Product.extend Q hc ?_ ⟨F,hF⟩).trans_eq ?_
  · intro I _ f g A hA
    rw [he]
    simp only [hA]
    exact Product.sum_nonneg μ θ π hθ hinv hm hp (fun i => (f i).comp ⟨π,hπ⟩)
      (fun i => (g i).comp ⟨π,hπ⟩) (fun i x => congrArg (f i) (hid x))
      (fun i x => congrArg (g i) (hid x))
  · rw [he]
    simp only [ContinuousMap.coe_mk,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect
