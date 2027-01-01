module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Tuple
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! A continuous multilinear assembly on the common space of graph
measures. Reweighting uses only Borel tables and the area bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


variable [Fintype J]

def reorder (x : Fin (Fintype.card J) → Graph) := x ∘ Fintype.equivFin J

theorem measurable_reorder : Measurable (reorder (J := J)) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (Fintype.equivFin J j)

def tensor (J : Type) [Fintype J] :
    ContinuousMultilinearMap ℝ (fun _ : J => N Graph) (N (J → Graph)) :=
  (N.reindex reorder measurable_reorder).compContinuousMultilinearMap
    (ContinuousMultilinearMap.domDomCongr (Fintype.equivFin J).symm
      (N.tensor Graph (Fintype.card J)))

theorem tensor_bound : ‖tensor J‖ ≤ 1 := by
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (N.norm_reindex_le _ _)).trans ?_)
  rw [ContinuousMultilinearMap.norm_domDomCongr]
  exact N.norm_tensor_le _ _

theorem tensor_dirac (g : J → Graph) : tensor J (fun j => N.dirac (g j)) = N.dirac g := by
  let e := Fintype.equivFin J
  change N.reindex reorder measurable_reorder (N.tensor Graph _ (fun i => N.dirac ((g ∘ e.symm) i))) = _
  rw [N.tensor_dirac,N.reindex_dirac]
  exact congrArg N.dirac (funext fun i => congrArg g (e.symm_apply_apply i))

namespace Model

variable (M : Model F) (s : ℝ)

def quotient (g : J → Graph) := M.price s (pool g) / ∏ j, M.price s (g j)

theorem measurable_quotient : Measurable (M.quotient (J := J) s) :=
  ((M.measurable_price s).comp measurable_pool).div
    (Finset.measurable_prod _ fun j _ => (M.measurable_price s).comp (measurable_pi_apply j))

variable [Nonempty J]

theorem quotient_bound (g : J → Graph) : |M.quotient s g| ≤ 1 := by
  have hd := Finset.prod_pos (s := Finset.univ) (fun j _ => M.price_pos s (g j))
  rw [quotient,abs_of_pos (div_pos (M.price_pos _ _) hd),div_le_iff₀ hd,one_mul]
  exact M.pool_price g s

def assemble (J : Type) [Fintype J] [Nonempty J] : N (J → Graph) →L[ℝ] N Graph :=
  N.push pool (M.quotient s) measurable_pool (M.measurable_quotient s) zero_le_one
    (M.quotient_bound s)

def collect (J : Type) [Fintype J] [Nonempty J] :
    ContinuousMultilinearMap ℝ (fun _ : J => N Graph) (N Graph) :=
  (M.assemble s J).compContinuousMultilinearMap (tensor J)

theorem collect_bound : ‖M.collect s J‖ ≤ 1 :=
  (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (N.norm_push_le _ _ _ _ _ _)).trans tensor_bound)

theorem collect_raw (g : J → Graph) :
    M.collect s J (fun j => M.raw s (g j)) = M.raw s (pool g) := by
  change M.assemble s J (tensor J (fun j => M.price s (g j) • N.dirac (g j))) = _
  rw [(tensor J).map_smul_univ (fun j => M.price s (g j)) (fun j => N.dirac (g j)),
    map_smul,tensor_dirac,assemble,N.push_dirac,smul_smul,quotient,
    mul_div_cancel₀ _ (Finset.prod_pos (fun j _ => M.price_pos s (g j))).ne']
  rfl

end Model


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
