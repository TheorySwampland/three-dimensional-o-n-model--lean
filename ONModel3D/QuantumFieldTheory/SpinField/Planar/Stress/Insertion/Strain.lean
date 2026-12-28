module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Model

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff

/-! For disjoint magnetic supports a single scale separates every magnetic
pair. At all finer cutoffs the deleted part is exactly the center tail. -/

open WardFlux

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}
  {A : Point 2 → Tensor} {f : Fin n → SpinTest 2}

theorem SplitTail.collision_of_pairwise (ht : SplitTail G Δ B f A (centerMask n))
    (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hd : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) :
    SplitTail G Δ B f A (collisionMask n) := by
  intro ε hε
  filter_upwards [ht ε hε,
    apart_eventually (magneticSupport_compact hf) (magneticSupport_injective hd)] with k hk hd'
  filter_upwards [hk] with t h'
  refine lt_of_eq_of_lt (congrArg abs (integral_congr_ae ?_)) h'
  refine Eventually.of_forall fun p => ?_
  dsimp only
  by_cases hy : p.2 ∈ magneticSupport f
  · rw [collisionMask_cons, (hd' _ hy).mask_one, mul_one, centerMask_cons]
  · have hp : p ∉ Insertion.testSupport f A := fun h => hy h.2
    rw [Insertion.splitDensity_outside G Δ B t hp, mul_zero, mul_zero]

theorem HasCenterTail.strainTail (ht : HasCenterTail G Δ B) :
    HasStrainTail G Δ B := by
  intro m u hu hd v hv
  exact (ht m u hu _ (strain_isWindow hv)).collision_of_pairwise hu hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
