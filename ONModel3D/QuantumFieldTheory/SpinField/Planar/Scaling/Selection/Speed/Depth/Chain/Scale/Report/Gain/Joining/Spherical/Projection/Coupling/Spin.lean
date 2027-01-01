module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Packet

/-! A common internal sign on the ordinary slot and on each of
the two normal measures. It preserves the norm of the full carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Mark (negative)
open Mark.Orbit (polarity push)
open Slot (Mass)
open Mixed (Graph)
open Registration (Model)
open Letter.Period.Magnetic (N)
open Atlas (Cell)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {u : ℝ} {n : ℕ}


theorem neg_twice (x : N Graph) : Polarity.neg (Polarity.neg x) = x := by
  apply N.ext
  intro L
  simp only [Polarity.neg,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun g => ?_)
  simp only [N.pull_apply,id_eq,Function.comp_apply]
  rw [← mul_assoc,← sq,← sq_abs,Mark.Orbit.abs_polarity,one_pow,one_mul]

theorem neg_cost (x : N Graph) : ‖Polarity.neg x‖ = ‖x‖ := by
  have he (y : N Graph) : ‖Polarity.neg y‖ ≤ ‖y‖ :=
    (Polarity.neg.le_of_opNorm_le Polarity.norm_neg y).trans_eq (one_mul _)
  exact le_antisymm (he _) ((congrArg (‖·‖) (neg_twice x)).symm.trans_le (he _))

def spin : Carrier.Common (Mass F' u) ≃ₗᵢ[ℝ] Carrier.Common (Mass F' u) where
  toFun x := ((push negative x.1.1,Polarity.neg x.1.2),Polarity.neg x.2)
  invFun x := ((push negative x.1.1,Polarity.neg x.1.2),Polarity.neg x.2)
  left_inv x := by simp only [Coordinate.twice,neg_twice]
  right_inv x := by simp only [Coordinate.twice,neg_twice]
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add]; rfl
  map_smul' c x := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]; rfl
  norm_map' x := by
    change ‖((push negative x.1.1,Polarity.neg x.1.2),Polarity.neg x.2)‖ = ‖x‖
    simp only [Prod.norm_def,Coordinate.preserves,neg_cost]

theorem spin_apply (x : Carrier.Common (Mass F' u)) :
    spin x = ((push negative x.1.1,Polarity.neg x.1.2),Polarity.neg x.2) := rfl

theorem spin_twice (x : Carrier.Common (Mass F' u)) : spin (spin x) = x :=
  spin.symm_apply_apply x

theorem spin_total (x : Carrier.Common (Mass F' u)) :
    Carrier.total (spin x) = Polarity.neg (Carrier.total x) :=
  (map_add Polarity.neg x.1.2 x.2).symm

theorem spin_regular (x : Carrier.Common (Mass F' u)) :
    Carrier.regular (spin x) = push negative (Carrier.regular x) := rfl

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
