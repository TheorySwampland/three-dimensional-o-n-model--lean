module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Assembly
import Mathlib.Tactic.Positivity

/-! A second-round product of several registered packets uses their
spherical representatives. A singleton packet passes through the
separate identity map, retaining its ordinary local component. -/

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

variable {κ I J : Type} {F : Frame κ} (M : Model F) [Fintype J] [Nonempty J]
    (u : I → Atlas.Space) (s : ℝ) (y : Finset I)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U)

def collect (J : Type) [Fintype J] [Nonempty J] :
    ContinuousMultilinearMap ℝ (fun _ : J => Common E) (Common E) :=
  ((packet M u s y S P).comp (M.restrict u s y)).compContinuousMultilinearMap
    ((M.collect s J).compContinuousLinearMap (fun _ => total))

theorem collect_bound :
    ‖collect M u s y S P J‖ ≤ (1+‖S‖*‖P‖)*2^Fintype.card J := by
  have he : ‖(packet M u s y S P).comp (M.restrict u s y)‖ ≤ 1+‖S‖*‖P‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (M.restrict_bound _ _ _)).trans (packet_bound ..))
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul he ?_ (norm_nonneg _) (by positivity))
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) (M.collect_bound s)).trans ?_)
  rw [prod_const,card_univ]
  exact pow_le_pow_left₀ (norm_nonneg _) total_norm _

theorem collect_read (t : J → Finset I) (ha : M.Apart u s t) (hy : ∀ j, t j ⊆ y)
    (x : J → Common E) (g : J → Graph) (hg : ∀ j, M.Valid u s (t j) (g j))
    (hx : ∀ j, total (x j) = M.raw s (g j)) :
    total (collect M u s y S P J x) = M.raw s (pool g) := by
  let z : M.Label u s y := ⟨pool g,Model.combine hg ha hy⟩
  change total (packet M u s y S P (M.restrict u s y
    (M.collect s J (fun j => total (x j))))) = _
  simp only [hx,Model.collect_raw]
  rw [M.restrict_raw u s y z,packet_atom]

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
