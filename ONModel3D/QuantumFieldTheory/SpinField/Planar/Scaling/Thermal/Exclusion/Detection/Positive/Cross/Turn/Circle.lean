module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Turn

/-! Internal rotations of the original spin field. The resulting
isometries on the Gibbs plane form an action of the entire circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction.WallGate.Thin.Field (rotate_preserving)
open Wall (vacuum Observable)
open LayerBridge.Twist (quarter)

def rotate (a : Circle) := rotateConfig (XY.spinMul a)

theorem preserving (a : Circle) : MeasurePreserving (rotate a) vacuum vacuum :=
  rotate_preserving NonGaussian.Threshold.free_at_chi a

def act (a : Circle) : Space →ₗᵢ[ℝ] Space := Lp.compMeasurePreservingₗᵢ ℝ _ (preserving a)

theorem act_quarter : act quarter = Mixing.spin := rfl

theorem act_ae (a : Circle) (x : Space) : ⇑(act a x) =ᵐ[vacuum] x ∘ rotate a :=
  Lp.coeFn_compMeasurePreserving _ (preserving a)

theorem rotate_one (σ : SpinConfiguration 2) : rotate 1 σ = σ := by
  funext x
  apply XY.point.injective
  exact (XY.point_rotate 1 (σ x)).trans (one_mul _)

theorem rotate_mul (a b : Circle) (σ : SpinConfiguration 2) :
    rotate a (rotate b σ) = rotate (a*b) σ := by
  funext x
  apply XY.point.injective
  change XY.point (rotateSpin (XY.spinMul a) (rotateSpin (XY.spinMul b) (σ x))) =
    XY.point (rotateSpin (XY.spinMul (a*b)) (σ x))
  rw [XY.point_rotate,XY.point_rotate,XY.point_rotate,mul_assoc]

theorem act_one (x : Space) : act 1 x = x := by
  apply Lp.ext
  simpa only [Function.comp_def,rotate_one] using act_ae 1 x

theorem act_mul (a b : Circle) (x : Space) : act a (act b x) = act (a*b) x := by
  apply Lp.ext
  filter_upwards [act_ae a (act b x),(preserving a).quasiMeasurePreserving.ae (act_ae b x),
    act_ae (a*b) x] with σ h₁ h₂ h₃
  refine (h₁.trans h₂).trans (Eq.trans ?_ h₃.symm)
  simp only [Function.comp_apply,rotate_mul,mul_comm b a]

theorem act_pos (a : Circle) {x : Space} (hx : 0 ≤ᵐ[vacuum] ⇑x) :
    0 ≤ᵐ[vacuum] ⇑(act a x) := by
  filter_upwards [(preserving a).quasiMeasurePreserving.ae hx,act_ae a x] with σ hi hj
  exact hi.trans_eq hj.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
