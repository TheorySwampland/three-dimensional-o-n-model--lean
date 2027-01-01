module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
import Mathlib.Tactic.Positivity

/-! Put a registered measure into the mixed component of a cell or
a larger support, in the same coordinates as the ordinary graph
column. The spherical realization can be read back without error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

open Registration Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

variable {κ I J : Type} {F : Frame κ} (M : Model F)
    (u : I → Atlas.Space) (s : ℝ) (t : Finset I)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U)

abbrev Common (E : Type) := State E (N Graph)

def packet : M.support u s t →L[ℝ] Common E :=
  (enter S P).comp (place.comp (M.forget u s t))

theorem packet_bound : ‖packet M u s t S P‖ ≤ 1+‖S‖*‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine ((enter S P).le_of_opNorm_le (enter_bound S P) _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change ‖place (E := E) (M.forget u s t x)‖ ≤ _
  rw [place_norm]
  exact ((M.forget u s t).le_of_opNorm_le (M.forget_bound _ _ _) _).trans_eq (one_mul _)

theorem packet_read (x : M.support u s t) :
    total (packet M u s t S P x) = M.forget u s t x := by
  change 0 + M.forget u s t x = _
  exact zero_add _

theorem packet_clear (x : M.support u s t) :
    leave S P (packet M u s t S P x) = place (M.forget u s t x) :=
  leave_enter S P _

theorem packet_atom (x : M.Label u s t) :
    total (packet M u s t S P (M.atom x)) = M.raw s x.val :=
  (packet_read ..).trans (M.forget_atom _ _ _ _)

def extract : Common E →L[ℝ] M.support u s t := (M.restrict u s t).comp total

theorem extract_bound : ‖extract (E := E) M u s t‖ ≤ 2 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (M.restrict_bound _ _ _)).trans total_norm)

theorem extract_packet (x : M.support u s t) :
    extract M u s t (packet M u s t S P x) = x := by
  rw [extract,ContinuousLinearMap.comp_apply,packet_read,M.recover]

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
