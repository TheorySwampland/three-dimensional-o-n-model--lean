module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.State
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! In the new coordinates the high condition is tested on the
ordinary component alone. Both spherical components and their sum
are unchanged by this coordinate change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

variable (Q : E →L[ℝ] U) (S : U →L[ℝ] E) (P : G →L[ℝ] U)

def coordinate : State E G →L[ℝ] U := Q.comp regular

def insert : U →L[ℝ] State E G := pure.comp S

def enter : State E G →L[ℝ] State E G := encode (S.comp P)

def leave : State E G →L[ℝ] State E G := encode (-(S.comp P))

theorem enter_leave (x : State E G) : enter S P (leave S P x) = x :=
  (shear (S.comp P)).apply_symm_apply x

theorem leave_enter (x : State E G) : leave S P (enter S P x) = x :=
  (shear (S.comp P)).symm_apply_apply x

theorem enter_pure (x : E) : enter S P (pure x) = pure x := by
  change ((x + S (P 0),0),0) = ((x,(0:G)),(0:G))
  rw [map_zero,map_zero,add_zero]

theorem leave_pure (x : E) : leave S P (pure x) = pure x := by
  exact (congrArg (leave S P) (enter_pure S P x).symm).trans (leave_enter S P (pure x))

theorem enter_bound : ‖enter S P‖ ≤ 1+‖S‖*‖P‖ :=
  (encode_norm _).trans (add_le_add le_rfl (S.opNorm_comp_le P))

theorem leave_bound : ‖leave S P‖ ≤ 1+‖S‖*‖P‖ := by
  refine (encode_norm _).trans ?_
  rw [norm_neg]
  exact add_le_add le_rfl (S.opNorm_comp_le P)

theorem coordinate_bound : ‖coordinate (G := G) Q‖ ≤ ‖Q‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => Q.le_opNorm_of_le (first x)

theorem insert_bound : ‖insert (G := G) S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [insert,ContinuousLinearMap.comp_apply,pure_norm]
  exact S.le_opNorm _

theorem retract (he : ∀ x, Q (S x) = x) (x : U) :
    coordinate Q (insert (G := G) S x) = x := he _

theorem entered (he : ∀ x, Q (S x) = x) (x : State E G) :
    coordinate Q (enter S P x) = Q x.1.1 + P x.2 := by
  change Q (x.1.1 + S (P x.2)) = _
  rw [map_add,he]

theorem cancel (he : ∀ x, Q (S x) = x) (x : State E G) :
    Q (leave S P x).1.1 + P x.2 = coordinate Q x :=
  (entered Q S P he (leave S P x)).symm.trans (congrArg (coordinate Q) (enter_leave S P x))

theorem keep (x : State E G) : total (leave S P x) = total x := rfl

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
