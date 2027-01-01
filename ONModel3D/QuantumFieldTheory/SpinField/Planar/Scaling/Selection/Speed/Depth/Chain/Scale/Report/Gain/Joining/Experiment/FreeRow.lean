module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.DenseLabel
import Mathlib.Tactic.Positivity

/-! Select exact low rows with controlled perpendicular cost using only labels from the dense restricted set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter QFTInfra.Foundation
open Selection.Network
open Selection.Network.Eliminate (Label pointVector turned)
open Selection.Letter.Packet.Field.Annulus.Symmetry (moved_point)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Stress Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (Separates combine)
open scoped Classical RealInnerProductSpace Topology

namespace Price

variable {a b Δ : ℝ} {Q : FieldLaw 2}

open InnerProductSpace (rankOne rankOne_apply norm_rankOne)
open Selection.Network.Eliminate (realize realize_apply)
variable {W : Submodule ℝ (space Q Δ)} [FiniteDimensional ℝ W]
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ W)

def extendRow : (FreeLabel a b →₀ ℝ) →ₗ[ℝ] Label a b →₀ ℝ :=
  Finsupp.linearCombination ℝ fun w => Finsupp.single w.val 1

theorem extend_combine (c : FreeLabel a b →₀ ℝ) :
    combine (pointVector Q Δ) (extendRow c) = combine (freeVector Q Δ) c := by
  have he : (Finsupp.linearCombination ℝ (pointVector Q Δ (a := a) (b := b))).comp extendRow =
      Finsupp.linearCombination ℝ (freeVector Q Δ) := by
    refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
    change Finsupp.linearCombination ℝ (pointVector Q Δ)
      (extendRow (Finsupp.single w 1)) =
      Finsupp.linearCombination ℝ (freeVector Q Δ) (Finsupp.single w 1)
    rw [extendRow,Finsupp.linearCombination_single,one_smul,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    rfl
  exact DFunLike.congr_fun he c

theorem free_rows (s : Selection.Letter.Packet.Field.Radial.System Q Δ)
    (h : Dense ((Submodule.span ℝ (Template.annulus Q Δ a b)) : Set (space Q Δ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : κ → FreeLabel a b →₀ ℝ,
      W.orthogonalProjectionOnto.comp (realize e (extendRow ∘ c) Q Δ) = 1 ∧
      ‖realize e (extendRow ∘ c) Q Δ - W.subtypeL‖ ≤ ε := by
  let δ := ε / ((Fintype.card κ : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t⟩ := (free_separates s h).table (by simp) (by simp) le_top e hδ
  refine ⟨t.row,?_,?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.comp_apply,realize_apply,map_sum]
    simp only [Function.comp_apply,extend_combine,map_smul,t.projection,e.sum_repr']
    rfl
  have hs : W.subtypeL = ∑ i, rankOne ℝ (e i).val (e i) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simpa only [sum_apply,rankOne_apply,map_sum,map_smul] using!
      (congrArg W.subtypeL (e.sum_repr' x)).symm
  rw [hs,realize,← Finset.sum_sub_distrib]
  simp only [Function.comp_apply,extend_combine]
  refine (norm_sum_le Finset.univ (fun i => rankOne ℝ (t.vector i) (e i) -
    rankOne ℝ (e i).val (e i))).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => δ) ?_) ?_
  · intro i _
    rw [← sub_apply,← map_sub,norm_rankOne,e.orthonormal.1,mul_one]
    exact (t.close i).le
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
    (mul_div_cancel₀ ε (by positivity))

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
