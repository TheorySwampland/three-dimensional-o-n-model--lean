module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Printed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Row

/-! Changing the common unit of an unmarked pattern commutes with placement in a second chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Unit

open Finset Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical
open Mixed.Terminal (Same law_single)
open Registration
open Registration.Arm (Anchor)

variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ : ℝ}
    {U : Atlas.Space}


theorem single (p : Grade.Sample l b η C A Δ) (z w : Atlas.Space)
    (a ρ t : Spacing) (x : Point 2) (i : Fin 2) :
    Same p.L (token ℝ (Mixed.leg z w (x,a*ρ,i)))
      (((a.val/t.val)^p.δ) • token ℝ (Mixed.leg z w (x,t*ρ,i))) := by
  have he := law_single p.K p.δ (Mixed.leg z w (x,a*ρ,i)) (Mixed.scale z w x * (t*ρ))
  have hr : (Mixed.leg z w (x,a*ρ,i)).2.1.val / (Mixed.scale z w x * (t*ρ)).val =
      a.val/t.val := by
    change (Mixed.scale z w x).val * (a.val * ρ.val) /
      ((Mixed.scale z w x).val * (t.val * ρ.val)) = _
    rw [mul_div_mul_left _ _ (Mixed.scale z w x).property.ne',
      mul_div_mul_right _ _ ρ.property.ne']
  rw [hr] at he
  exact he

theorem pattern (p : Grade.Sample l b η C A Δ) (z : Anchor U)
    (a ρ t : Spacing) (w : Atlas.Space) (d : Flow.Pattern) :
    Same p.L (Mixed.lift ℝ z.pole w (word ℝ (d.at a (z.center,ρ))))
      ((((a.val/t.val)^p.δ)^d.size) • word ℝ ((Patch.image z ρ t d).place w)) := by
  rw [Mixed.lift_word]
  have hh := Same.product (a := univ) (fun i _ =>
    single p z.pole w a ρ t (z.center + ρ.val • d.point i) (d.color i))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Unit
end
