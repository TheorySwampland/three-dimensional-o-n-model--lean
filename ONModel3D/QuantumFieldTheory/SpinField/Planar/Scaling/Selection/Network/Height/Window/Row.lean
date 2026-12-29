module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Inverse
import Mathlib.Tactic.Linarith

/-! Finite tables of bounded readings. The inner table projects exactly
to the basis of the band. The outer one is chosen later and is as close
to the dual basis as desired. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window

open Critical MeasureTheory QFTInfra.Foundation
open Letter.Packet.Field.Radial (System)
open Letter.Packet.Field.Plane (chamber remote)
open Recovery.Layer.Match.Sphere (unit)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (Separates combine)
open InnerProductSpace (rankOne rankOne_apply norm_rankOne)
open ContinuousLinearMap (adjoint)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ δ : ℝ} {W : Submodule ℝ (space Q Δ)} [FiniteDimensional ℝ W]
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ W)

/-- Send the basis of the band to a given table of radial vectors. -/
def synth (v : κ → space Q Δ) : W →L[ℝ] space Q Δ := ∑ i, rankOne ℝ (v i) (e i)

omit [FiniteDimensional ℝ W] in
theorem synth_apply (v : κ → space Q Δ) (x : W) : synth e v x = ∑ i, ⟪e i,x⟫ • v i := by
  simp only [synth,sum_apply,rankOne_apply]

omit [FiniteDimensional ℝ W] in
theorem synth_basis (v : κ → space Q Δ) (i : κ) : synth e v (e i) = v i := by
  classical
  rw [synth_apply]
  simp only [e.inner_eq_ite,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true]

theorem dual_apply (v : κ → space Q Δ) (x : space Q Δ) :
    adjoint (synth e v) x = ∑ i, ⟪v i,x⟫ • e i := by
  rw [← e.sum_repr' (adjoint (synth e v) x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,synth_basis]

private theorem combined {I : Type*} [AddCommGroup I] [Module ℝ I] (T : I →ₗ[ℝ] space Q Δ)
    (c : I →₀ ℝ) : combine T c = T (c.sum fun i a => a • i) := by
  rw [combine,map_finsuppSum]
  simp only [map_smul]

/-- Any linear family separating the radial space contains such rows. -/
theorem rows {I : Type*} [AddCommGroup I] [Module ℝ I] (T : I →ₗ[ℝ] space Q Δ)
    (h : Separates ⊤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : κ → I, W.orthogonalProjectionOnto.comp (synth e (T ∘ c)) = 1 ∧
      ‖synth e (T ∘ c) - W.subtypeL‖ ≤ ε := by
  let δ := ε / ((Fintype.card κ : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t⟩ := h.table (by simp) (by simp) le_top e hδ
  have hv (i : κ) : T ((t.row i).sum fun i a => a • i) = t.vector i := (combined T _).symm
  refine ⟨fun i => (t.row i).sum fun i a => a • i,?_,?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.comp_apply,synth_apply,map_sum]
    simp only [map_smul,Function.comp_apply,combined T _ |>.symm,t.projection,e.sum_repr']
    rfl
  have hs : W.subtypeL = ∑ i, rankOne ℝ (e i).val (e i) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simpa only [sum_apply,rankOne_apply,map_sum,map_smul] using!
      (congrArg W.subtypeL (e.sum_repr' x)).symm
  rw [hs,synth,← Finset.sum_sub_distrib]
  simp only [Function.comp_apply,hv]
  refine (norm_sum_le Finset.univ (fun i => rankOne ℝ (t.vector i) (e i) -
    rankOne ℝ (e i).val (e i))).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => δ) ?_) ?_
  · intro i _
    rw [← sub_apply,← map_sub,norm_rankOne,e.orthonormal.1,mul_one]
    exact (t.close i).le
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ ε (by positivity))

variable (s : System Q Δ) {c : Spacing}

/-- The inner table is fixed before the accuracy of the outer one. -/
theorem prepare (hc : c.val ≤ 1) :
    ∃ X : κ → readings (chamber 0 c),
      let f := synth e (inner s hc ∘ X)
      W.orthogonalProjectionOnto.comp f = 1 ∧ ‖f‖ ≤ 2 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 → ∃ Y : κ → readings (remote 0 unit),
        let g := adjoint (synth e (outer s ∘ Y))
        ‖g - W.orthogonalProjectionOnto‖ ≤ δ ∧ ‖g‖ ≤ 2 ∧ ‖g.comp f - 1‖ ≤ 1/4 := by
  obtain ⟨X,hX,hf⟩ := rows e (inner s hc) (inner_separates s hc) zero_lt_one
  have hf' := Eliminate.column_bound hf
  refine ⟨X,hX,hf',fun δ hδ hδ' => ?_⟩
  obtain ⟨Y,_,hY⟩ := rows e (outer s) (outer_separates s) hδ
  obtain ⟨hg,hg'⟩ := Eliminate.dual_bound hY (hδ'.trans (by norm_num))
  exact ⟨Y,hg,hg',Eliminate.gram hX hf' (hg.trans hδ')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window
end
