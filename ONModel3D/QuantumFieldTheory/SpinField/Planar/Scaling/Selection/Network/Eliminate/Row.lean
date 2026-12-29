module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Table
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate

open Critical QFTInfra.Foundation Stress Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (Separates combine)
open InnerProductSpace (rankOne rankOne_apply norm_rankOne)
open scoped RealInnerProductSpace

/-- Labels for the finite rows are actual words, independent of the field law. -/
abbrev Label (a b : ℝ) :=
  {w : Word // ∀ i, a < radius (w.point i) ∧ radius (w.point i) < b}

def pointVector (Q : FieldLaw 2) (Δ : ℝ) {a b : ℝ} (w : Label a b) : space Q Δ :=
  vector (magneticExtension (normalizedKernel Q)) Δ w.val

variable {Q : FieldLaw 2} {Δ a b ε : ℝ}

private theorem separates (h : Dense ((Submodule.span ℝ (Template.annulus Q Δ a b)) :
    Set (space Q Δ))) :
    Separates ⊤ (pointVector Q Δ (a := a) (b := b)) := by
  intro v _ hv
  have ht := Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp h)
  suffices v ∈ (Submodule.span ℝ (Template.annulus Q Δ a b))ᗮ by
    rwa [ht,Submodule.mem_bot] at this
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact hv ⟨w,hw⟩
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]

variable {W : Submodule ℝ (space Q Δ)} [FiniteDimensional ℝ W]
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ W)

/-- Synthesis from the same coefficient list at arbitrary normalized laws. -/
def realize (c : κ → Label a b →₀ ℝ) (P : FieldLaw 2) (d : ℝ) : W →L[ℝ] space P d :=
  ∑ i, rankOne ℝ (combine (pointVector P d) (c i)) (e i)

omit [FiniteDimensional ℝ W] in
theorem realize_apply (c : κ → Label a b →₀ ℝ) (P : FieldLaw 2) (d : ℝ) (x : W) :
    realize e c P d x =
      ∑ i, ⟪e i,x⟫ • combine (pointVector P d) (c i) := by
  simp only [realize,sum_apply,rankOne_apply]

/-- The projection is exact while the perpendicular component can be made
small in operator norm. Both rows can therefore be selected independently. -/
theorem rows (h : Dense ((Submodule.span ℝ (Template.annulus Q Δ a b)) :
    Set (space Q Δ))) (hε : 0 < ε) :
    ∃ c : κ → Label a b →₀ ℝ, W.orthogonalProjectionOnto.comp (realize e c Q Δ) = 1 ∧
      ‖realize e c Q Δ - W.subtypeL‖ ≤ ε := by
  let δ := ε / ((Fintype.card κ : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t⟩ := (separates h).table (by simp) (by simp) le_top e hδ
  refine ⟨t.row,?_,?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.comp_apply,realize_apply,map_sum]
    simp only [map_smul,t.projection,e.sum_repr']
    rfl
  have hs : W.subtypeL = ∑ i, rankOne ℝ (e i).val (e i) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simpa only [sum_apply,rankOne_apply,map_sum,map_smul] using!
      (congrArg W.subtypeL (e.sum_repr' x)).symm
  rw [hs,realize,← Finset.sum_sub_distrib]
  refine (norm_sum_le Finset.univ (fun i => rankOne ℝ (t.vector i) (e i) -
    rankOne ℝ (e i).val (e i))).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => δ) ?_) ?_
  · intro i _
    rw [← sub_apply,← map_sub,norm_rankOne,e.orthonormal.1,mul_one]
    exact (t.close i).le
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ ε (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
end
