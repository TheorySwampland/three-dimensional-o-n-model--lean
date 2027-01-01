module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Apart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Assemble a compatible collection on a parent support. The product
estimate is per input, including when the union is disconnected. -/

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


open Atlas Pressure.Geometry

namespace Model

variable {M : Model F} [Fintype J] [Nonempty J] {t : J → Finset (Cell (n*b))} {y : Finset (Cell n)}
    {hh : 0 ≤ H}

variable (hn : 0 < n) (hb' : 4 ≤ b) (hb : 0 < b)
    (ht : ∀ j, (contact (n*b) H hh).Connected (t j)) (hH : 16 ≤ H) (hL : H ≤ 3*M.radius)

def gather (y : Finset (Cell n)) :
    ContinuousMultilinearMap ℝ (fun _ : J => N Graph) (M.Space n y) :=
  (M.restrict Cell.center (1/(n:ℝ)) y).compContinuousMultilinearMap
    ((M.collect (1/(n:ℝ)) J).compContinuousLinearMap
      (fun j => bundle hn hb' hb (ht j) hH hL))

theorem gather_bound : ‖gather hn hb' hb ht hH hL y‖ ≤ ∏ j, M.tariff H b (t j) := by
  unfold gather
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (M.restrict_bound _ _ _)).trans ?_)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (M.collect_bound _)).trans ?_)
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => bundle_bound ..)

variable (ha : M.Apart Cell.center (1/((n*b:ℕ):ℝ)) t)
    (hy : ∀ j, (t j).image (Cell.parent hb) ⊆ y)
    (g : J → Graph) (hg : ∀ j, M.Valid Cell.center (1/((n*b:ℕ):ℝ)) (t j) (g j))

omit [Nonempty J] in
include ha hy hg hn hb' hH hL in
theorem gather_valid :
    M.Valid Cell.center (1/(n:ℝ)) y (pool g) := by
  refine recenter (combine hg ha (S := univ.biUnion t) (fun j => subset_biUnion_of_mem t (mem_univ j)))
    fun i hi => ?_
  obtain ⟨j,_,hi⟩ := mem_biUnion.mp hi
  refine ⟨_,hy j (mem_image_of_mem _ hi),
    (add_le_add (Cell.parent_dist hb i) le_rfl).trans ?_⟩
  refine (add_le_add ?_ le_rfl).trans (room hn hb' hL)
  field_simp
  linarith

include ha hy hg in
theorem gather_raw :
    gather hn hb' hb ht hH hL y (fun j => M.raw (1/((n*b:ℕ):ℝ)) (g j)) =
      M.atom (p := Cell.center) ⟨pool g,gather_valid hn hb' hb hH hL ha hy g hg⟩ := by
  change M.restrict _ _ _ (M.collect _ J (fun j => bundle hn hb' hb (ht j) hH hL
    (M.raw (1/((n*b:ℕ):ℝ)) (g j)))) = _
  simp only [bundle_raw hn hb' hb (ht _) hH hL _ (hg _),collect_raw]
  exact M.restrict_raw Cell.center (1/(n:ℝ)) y ⟨pool g,gather_valid hn hb' hb hH hL ha hy g hg⟩

end Model


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
