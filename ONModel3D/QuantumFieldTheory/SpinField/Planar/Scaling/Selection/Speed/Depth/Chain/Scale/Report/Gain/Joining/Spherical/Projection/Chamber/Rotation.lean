module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Shifted

/-! Isometries of the two graph coordinates preserve the aligned
estimate, its regular readout and blindness to a pure picture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Projection.Carrier (State)
open QFTInfra.Foundation (Point)

variable {W U G : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q : W →L[ℝ] U} {s : U →L[ℝ] W} {T : W →L[ℝ] W}
    {D : State W G →L[ℝ] State W G} {K r c : ℝ} {z : Point 2}

def rotate (f : G ≃ₗᵢ[ℝ] G) : State W G ≃ₗᵢ[ℝ] State W G where
  toLinearEquiv := ((LinearEquiv.refl ℝ W).prodCongr f.toLinearEquiv).prodCongr f.toLinearEquiv
  norm_map' x := by
    change ‖((x.1.1,f x.1.2),f x.2)‖ = _
    simp only [Prod.norm_def,f.norm_map]

theorem rotate_apply (f : G ≃ₗᵢ[ℝ] G) (x : State W G) :
    rotate f x = ((x.1.1,f x.1.2),f x.2) := rfl

theorem rotate_pure (f : G ≃ₗᵢ[ℝ] G) (x : W) :
    rotate f (Carrier.pure x) = Carrier.pure x := by
  change ((x,f 0),f 0) = ((x,(0:G)),(0:G))
  rw [map_zero]

def turn (f g : G ≃ₗᵢ[ℝ] G) (D : State W G →L[ℝ] State W G) :=
  (rotate (W := W) g).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.comp (rotate f).toContinuousLinearEquiv.toContinuousLinearMap)

theorem turn_apply (f g : G ≃ₗᵢ[ℝ] G) (x : State W G) :
    turn f g D x = (rotate g).symm (D (rotate f x)) := rfl

theorem turn_blind (f g : G ≃ₗᵢ[ℝ] G) (hd : Carrier.Blind D) :
    Carrier.Blind (turn f g D) := by
  intro y
  change (D ((0,f y),f 0)).1.1 = 0
  rw [map_zero,hd]

theorem turn_aligned (f g : G ≃ₗᵢ[ℝ] G) (h : Carrier.Aligned q s T D z r c K) :
    Carrier.Aligned q s T (turn f g D) z r c K := by
  refine ⟨fun x hx => ?_,fun y => ?_,fun hz y => ?_⟩
  · rw [turn_apply,LinearIsometryEquiv.norm_map]
    exact (h.high (rotate f x) hx).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  · rw [turn_apply,rotate_pure]
    exact h.read y
  rw [turn_apply,rotate_pure,LinearIsometryEquiv.norm_map]
  exact h.cost hz y

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
