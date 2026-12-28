module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Inspection
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Orthogonal
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Internal quarter turns of the actual free XY configuration.
Averaging a preparation over its four images preserves positivity
and the sites where it is supported. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open FixedCenter.Large.Plane (re_point im_point)
open Wall (Observable vacuum)
open NonGaussian (betaChi)

def turn : SpinConfiguration 2 ≃ₜ SpinConfiguration 2 := rotateConfig (XY.spinMul quarter)

theorem turn_preserving : MeasurePreserving turn vacuum vacuum := by
  refine ⟨turn.measurable,?_⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (XY.freeState_isotropic NonGaussian.Threshold.betaChi_pos.le (XY.spinMul quarter))

private theorem point_turn (σ : SpinConfiguration 2) (x : Site) :
    XY.point (turn σ x) = quarter * XY.point (σ x) :=
  XY.point_rotate quarter _

theorem turn_first (σ : SpinConfiguration 2) (x : Site) :
    (turn σ x).val 0 = -(σ x).val 1 := by
  rw [← re_point,point_turn,← im_point]
  simp [XY.re,XY.im,coe_quarter,Complex.mul_re]

theorem turn_second (σ : SpinConfiguration 2) (x : Site) :
    (turn σ x).val 1 = (σ x).val 0 := by
  rw [← im_point,point_turn,← re_point]
  simp [XY.re,XY.im,coe_quarter,Complex.mul_im]

theorem turn_four (σ : SpinConfiguration 2) : turn (turn (turn (turn σ))) = σ := by
  funext x
  apply Subtype.ext
  ext i
  fin_cases i
  · change (turn (turn (turn (turn σ))) x).val 0 = (σ x).val 0
    rw [turn_first,turn_second,turn_first,turn_second,neg_neg]
  · change (turn (turn (turn (turn σ))) x).val 1 = (σ x).val 1
    rw [turn_second,turn_first,turn_second,turn_first,neg_neg]

def average (X : Observable) : Observable where
  toFun σ := (X σ + X (turn σ) + X (turn (turn σ)) + X (turn (turn (turn σ)))) / 4
  continuous_toFun := by fun_prop

theorem average_turn (X : Observable) (σ : SpinConfiguration 2) :
    average X (turn σ) = average X σ := by
  simp only [average,ContinuousMap.coe_mk,turn_four]
  ring

theorem average_nonneg {X : Observable} (hX : ∀ σ, 0 ≤ X σ) (σ : SpinConfiguration 2) :
    0 ≤ average X σ := by
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (hX _) (hX _)) (hX _)) (hX _)) (by norm_num)

theorem average_depends {X : Observable} {S : Set Site} (hX : DependsOn X S) :
    DependsOn (average X) S := by
  intro σ τ he
  have step {σ τ : SpinConfiguration 2} (he : ∀ x ∈ S, σ x = τ x) :
      ∀ x ∈ S, turn σ x = turn τ x := fun x hx =>
    congrArg (rotateSpin (XY.spinMul quarter)) (he x hx)
  simp only [average,ContinuousMap.coe_mk,hX he,hX (step he),hX (step (step he)),
    hX (step (step (step he)))]

def averaged (p : Wall.Pair) : Wall.Pair where
  A := p.A
  D := p.D
  nested := p.nested
  X := average p.X
  Y := average p.Y
  near := average_depends p.near
  far := average_depends p.far
  near_nonneg := average_nonneg p.near_nonneg
  far_nonneg := average_nonneg p.far_nonneg

theorem averaged_invariant (p : Wall.Pair) (σ : SpinConfiguration 2) :
    (averaged p).source (turn σ) = (averaged p).source σ :=
  congrArg₂ (· * ·) (average_turn p.X _) (average_turn p.Y _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
