module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Move

/-! # Moving both endpoints of a plane pairing

The field transformations act by composition. A spatial rotation
therefore carries a displacement to its ordinary matrix image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Selection.Letter.Packet.Field.Radial
open Current.Lattice.Unique (flipMatrix flipMatrix_orthogonal flipMatrix_mulVec)
open Selection.Letter.Packet.Field.Annulus (move move_preserving)
open Stress.Shear.Net.Law (motion motion_preserving pull pull_apply)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) M W)

private theorem motion_move {O : Tensor} (hO : O.transpose * O = 1) (x : Point 2) (ω : Field 2) :
    move x (motion 0 O hO ω) = motion 0 O hO (move (O.mulVec x) ω) := by
  apply ContinuousLinearMap.ext
  intro f
  change ω (pull 0 O.transpose _ (SchwartzMap.compSubConstCLM ℝ x f)) =
    ω (SchwartzMap.compSubConstCLM ℝ (O.mulVec x) (pull 0 O.transpose _ f))
  apply congrArg ω
  apply SchwartzMap.ext
  intro y
  rw [pull_apply,SchwartzMap.compSubConstCLM_apply,SchwartzMap.compSubConstCLM_apply,
    pull_apply,sub_zero,sub_zero,add_zero,add_zero,Matrix.mulVec_sub,Matrix.mulVec_mulVec,hO,
    Matrix.one_mulVec]

theorem turn_shift {O : Tensor} (hO : O.transpose * O = 1) (x : Point 2) (F : Ambient Q) :
    turn s hw hO (shift s x F) = shift s (O.mulVec x) (turn s hw hO F) := by
  have ht := motion_preserving 0 O hO s.regular hw
  have hx := move_preserving s.normalized x
  have hy := move_preserving s.normalized (O.mulVec x)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (shift s x F) ht,
    ht.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving F hx),
    Lp.coeFn_compMeasurePreserving (turn s hw hO F) hy,
    hy.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving F ht)] with ω h₁ h₂ h₃ h₄
  exact (h₁.trans h₂).trans ((congrArg (⇑F) (motion_move hO x ω)).trans (h₃.trans h₄).symm)

theorem shift_inner (x y : Point 2) (F G : Ambient Q) :
    ⟪shift s x F,shift s y G⟫ = ⟪F,shift s (y-x) G⟫ := by
  rw [← (shift s x).inner_map_map F (shift s (y-x) G),shift_add,add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
