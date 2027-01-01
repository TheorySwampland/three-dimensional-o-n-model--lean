module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Boost

/-! Project the imaginary rotation onto a prescribed invariant
subspace without changing either the initial data or the norm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open StressTensor.Unitarity
open Stress.Visible.Spin (Turn)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {β t : ℝ} {x y : E}

variable [FiniteDimensional ℝ E] {m : ℕ} {v : E}

theorem internal (W : Submodule ℝ E) (h : Stable A W) (hw : v ∈ W)
    (hv : A.C v = ((m:ℝ)*(m+1)) • v) :
    ∃ F G : ℝ → E, F 0 = v ∧ G 0 = 0 ∧ ∀ t : ℝ,
      HasDerivAt F (-A.X (G t)) t ∧ HasDerivAt G (A.X (F t)) t ∧
      ‖F t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧ ‖G t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧
      A.C (F t) = ((m:ℝ)*(m+1)) • F t ∧ A.C (G t) = ((m:ℝ)*(m+1)) • G t ∧
      F t ∈ W ∧ G t ∈ W := by
  let : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  obtain ⟨F,G,hF,hG,ht⟩ := boost A hv
  let P := W.starProjection
  have he : ∀ u, P (A.X u) = A.X (P u) := commute W (fun z hz => (h z hz).1) A.skewX
  refine ⟨P ∘ F,P ∘ G,?_,?_,?_⟩
  · exact (congrArg P hF).trans (Submodule.starProjection_eq_self_iff.mpr hw)
  · exact (congrArg P hG).trans (map_zero P)
  intro t
  obtain ⟨hf,hg,nf,ng,ef,eg⟩ := ht t
  have df := P.hasFDerivAt.comp_hasDerivAt t hf
  have dg := P.hasFDerivAt.comp_hasDerivAt t hg
  rw [map_neg,he] at df
  rw [he] at dg
  exact ⟨df,dg,(W.norm_starProjection_apply_le _).trans nf,
    (W.norm_starProjection_apply_le _).trans ng,project_eigen A W (preserves_C A W h) ef,
    project_eigen A W (preserves_C A W h) eg,W.starProjection_apply_mem _,W.starProjection_apply_mem _⟩

theorem internal_cycle (W : Submodule ℝ E) (h : Stable A W) (hw : v ∈ W)
    (hv : A.C v = ((m:ℝ)*(m+1)) • v) :
    ∃ F G : ℝ → E, F 0 = v ∧ G 0 = 0 ∧ ∀ t : ℝ,
      HasDerivAt F (-A.Y (G t)) t ∧ HasDerivAt G (A.Y (F t)) t ∧
      ‖F t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧ ‖G t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧
      A.C (F t) = ((m:ℝ)*(m+1)) • F t ∧ A.C (G t) = ((m:ℝ)*(m+1)) • G t ∧
      F t ∈ W ∧ G t ∈ W := by
  have h' : Stable (cycle A) W :=
    fun z hz => ⟨(h z hz).2.1,(h z hz).2.2,(h z hz).1⟩
  obtain ⟨F,G,hF,hG,ht⟩ := internal (cycle A) W h' hw (m := m) (by rw [cycle_C,hv])
  refine ⟨F,G,hF,hG,fun t => ?_⟩
  have he := ht t
  rw [cycle_C,cycle_C] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
