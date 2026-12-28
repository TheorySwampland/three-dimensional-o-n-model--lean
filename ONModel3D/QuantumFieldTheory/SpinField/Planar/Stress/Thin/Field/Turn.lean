module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Definition

/-! # Simultaneous rotation of all pinning directions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Field

/-- The denominator does not select an absolute phase. -/
theorem rotate_preserving (hν : IsFreeBoundaryState betaChi ν) (a : Circle) :
    MeasurePreserving (rotateConfig (XY.spinMul a)) ν.toMeasure ν.toMeasure := by
  have hb := NonGaussian.Threshold.betaChi_pos.le
  have hi : IsIsotropic ν := by
    rw [(XY.unique_free hb).unique hν (XY.freeState_free hb)]
    exact XY.freeState_isotropic hb
  refine ⟨(rotateConfig _).measurable, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (hi (XY.spinMul a))

theorem applyPins_rotate (a : Circle) (D S T : Finset Site) (t : Circle)
    (σ : SpinConfiguration 2) (η : Pattern 2 D) :
    applyPins D S T (a * t) (rotateConfig (XY.spinMul a) σ) (rotatePattern (XY.spinMul a) D η) =
      rotatePattern (XY.spinMul a) D (applyPins D S T t σ η) := by
  funext i
  change _ = rotateSpin (XY.spinMul a) (applyPins D S T t σ η i)
  by_cases hs : i.val ∈ S
  · simp only [applyPins, ite_eq_left hs]
    apply XY.point.injective
    rw [XY.point_rotate, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  by_cases ht : i.val ∈ T <;> simp only [applyPins, ite_eq_right hs, ht, ite_true, ite_false] <;> rfl

theorem mass_rotate (a : Circle) (D S T : Finset Site) (t : Circle)
    (σ : SpinConfiguration 2) :
    mass D S T (a * t) (rotateConfig (XY.spinMul a) σ) = mass D S T t σ := by
  have hz : (XY.spinMul a) ∘ (0 : Site → SpinSpace 2) = 0 := by
    ext x i
    simp
  rw [mass, mass, ← (rotatePattern_measurePreserving (XY.spinMul a) D).integral_comp
    (rotatePattern _ _).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [applyPins_rotate]
  simpa only [hz] using rotate_weight (XY.spinMul a) betaChi D 0 (applyPins D S T t σ η)

theorem raw_rotate (a : Circle) (s : ℕ) (c : Site) (S : Finset Site) (t : Circle)
    (σ : SpinConfiguration 2) :
    raw s c S (a * t) (rotateConfig (XY.spinMul a) σ) = raw s c S t σ := by
  simp only [raw, mass_rotate]

end Field

open Thin.Field

theorem pin_rotate (hν : IsFreeBoundaryState betaChi ν) (a : Circle)
    (s : ℕ) (c : Site) (S : Finset Site) (t : Circle) (σ : SpinConfiguration 2) :
    pin ν s c S (a * t) (rotateConfig (XY.spinMul a) σ) = pin ν s c S t σ := by
  rw [pin, raw_rotate, ← (rotate_preserving hν a).integral_comp (rotateConfig _).measurableEmbedding]
  simp only [raw_rotate, pin]

theorem H_turn (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i : Site)
    (σ : SpinConfiguration 2) :
    H ν s i (rotateConfig (XY.spinMul (-1)) σ) = Hπ ν s i σ := by
  simpa only [H, Hπ, neg_mul_neg, one_mul] using
    pin_rotate hν (-1) s (center s i) (block s i) (-1) σ

theorem Hπ_turn (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i : Site)
    (σ : SpinConfiguration 2) :
    Hπ ν s i (rotateConfig (XY.spinMul (-1)) σ) = H ν s i σ := by
  simpa only [H, Hπ, mul_one] using pin_rotate hν (-1) s (center s i) (block s i) 1 σ

theorem halfTurn (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) :
    Laplace.HalfTurn ν.toMeasure (H ν s) (Hπ ν s) := by
  intro V f
  have he : Laplace.read (Hπ ν s) V f =
      Laplace.read (H ν s) V f ∘ rotateConfig (XY.spinMul (-1)) := by
    funext σ
    simp only [Laplace.read, Function.comp_apply, H_turn hν]
  have hc : Continuous (Laplace.read (H ν s) V f) :=
    continuous_finsetSum V fun i _ => continuous_const.mul
      ((continuous_pin ν s (center s i) (block s i) 1).sub continuous_const)
  rw [he, ← Measure.map_map hc.measurable (rotateConfig _).measurable,
    (rotate_preserving hν (-1)).map_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
