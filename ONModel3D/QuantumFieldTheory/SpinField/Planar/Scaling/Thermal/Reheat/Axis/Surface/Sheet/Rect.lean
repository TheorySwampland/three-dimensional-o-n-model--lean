module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Prefix

/-! The one-block information bound after finitely many known
rectangles, with the marginal density at the actual coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Rect

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Detect.Displacement.Report (Layer.cmi Layer.marginalEntropy)
open LayerBridge.Exterior (read continuous_read)

def Bound (β : Length.Band) (r m : ℕ) (A : ℝ) : Prop :=
  ∀ (c : Site) (K : Finset (Site × Site)), K.card ≤ m →
    ∀ P Q : Finset Site, P ⊆ move c (box r) → Disjoint Q (move c (box (2*r))) →
      Disjoint P (K.biUnion rect) → Disjoint Q (K.biUnion rect) →
      Guard.information β (K.biUnion rect) P Q ≤ A

private theorem translated_mean (β : Length.Band)
    (a : Site) {F : SpinConfiguration 2 → ℝ} (hf : Continuous F) :
    (∫ σ, F (StatisticalMechanics.shift a σ) ∂(XY.freeState β).toMeasure) = ∫ σ, F σ ∂(XY.freeState β).toMeasure := by
  have hm := (translationInvariant_iff (XY.freeState β)).mp (Detect.Row.of_band β).reflected.stationary a
  rw [← StatisticalMechanics.integral_translate a (XY.freeState β) hf,hm]

private theorem window (β : Length.Band) (a : Site) (U : Finset Site)
    (η : Pattern 2 U) :
    windowDensity 2 (move a U) ((β:ℝ),XY.freeState β) (movePattern 2 a U η) =
      windowDensity 2 U ((β:ℝ),XY.freeState β) η := by
  have hc : Continuous (fun σ => conditionalDensity β U σ η) :=
    (continuous_conditionalDensity 2 U).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  rw [windowDensity_apply,windowDensity_apply,← translated_mean β a hc]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [conditionalDensity,conditionalDensity,weight_move,← integral_movePattern a U
    (QFTModel.ONModel3D.weight β (move a U) (fun x => (σ x).val))]
  simp only [weight_move]

theorem entropy (β : Length.Band) (a : Site) (U : Finset Site) :
    Layer.marginalEntropy β (XY.freeState β) (move a U) = Layer.marginalEntropy β (XY.freeState β) U := by
  have hm : Continuous (fun σ => Real.log (windowDensity 2 U ((β:ℝ),XY.freeState β) (read U σ))) :=
    ((windowDensity 2 U _).continuous.comp (continuous_read U)).log
      fun _ => (windowDensity_pos _ _ _).ne'
  rw [Layer.marginalEntropy,Layer.marginalEntropy,← translated_mean β a hm]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun σ => ?_))
  have he : read (move a U) σ = movePattern 2 a U (read U (StatisticalMechanics.shift a σ)) := by
    funext x
    obtain ⟨i,rfl⟩ := (moveIndex a U).surjective x
    rw [movePattern_apply]
    rfl
  dsimp only
  rw [he,window β]

private theorem unions (a : Site) (P Q : Finset Site) :
    move a (P ∪ Q) = move a P ∪ move a Q := Finset.map_union _ _

theorem translated_cmi (β : Length.Band) (a : Site) (J P Q : Finset Site) :
    Guard.information β (move a J) (move a P) (move a Q) = Guard.information β J P Q := by
  simp only [Guard.information,Layer.cmi,← unions, entropy β]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Rect
end
