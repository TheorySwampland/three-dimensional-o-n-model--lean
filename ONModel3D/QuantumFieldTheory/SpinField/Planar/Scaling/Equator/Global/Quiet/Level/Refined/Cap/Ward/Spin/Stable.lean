module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Casimir
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A real subspace stable under the coordinate rotations reduces the
angular generators and the Casimir. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open StressTensor.Unitarity
open Stress.Visible.Spin (Turn)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {β t : ℝ} {x y : E}

def Stable (A : Angular E) (W : Submodule ℝ E) : Prop :=
  ∀ x ∈ W, A.X x ∈ W ∧ A.Y x ∈ W ∧ A.Z x ∈ W

theorem derivative [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    {J : E →ₗ[ℝ] E} (R : Turn J) (h : ∀ t, R.move t x ∈ W) : J x ∈ W := by
  refine W.isClosed_of_finiteDimensional.mem_of_tendsto (R.velocity x).tendsto_slope_zero ?_
  exact Filter.Eventually.of_forall fun t => W.smul_mem _ (W.sub_mem (h _) (h _))

variable (W : Submodule ℝ E) [W.HasOrthogonalProjection]

theorem commute {J : E →ₗ[ℝ] E} (hj : ∀ x ∈ W, J x ∈ W)
    (hs : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) (x : E) :
    W.starProjection (J x) = J (W.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hj _ (W.starProjection_apply_mem x)) fun u hu => ?_
  rw [← map_sub,hs,W.starProjection_inner_eq_zero _ _ (hj u hu),neg_zero]

omit [W.HasOrthogonalProjection] in
theorem preserves_C (h : Stable A W) (x : E) (hx : x ∈ W) : A.C x ∈ W :=
  W.sub_mem (W.sub_mem (W.neg_mem (h _ (h x hx).1).1) (h _ (h x hx).2.1).2.1)
    (h _ (h x hx).2.2).2.2

theorem project_C (h : ∀ v ∈ W, A.C v ∈ W) (x : E) :
    W.starProjection (A.C x) = A.C (W.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h _ (W.starProjection_apply_mem x)) fun u hu => ?_
  change ⟪casimir A x - casimir A (W.starProjection x),u⟫ = 0
  rw [← map_sub,symmetric A]
  exact W.starProjection_inner_eq_zero _ _ (h u hu)

theorem project_eigen (h : ∀ v ∈ W, A.C v ∈ W) (hx : A.C x = β • x) :
    A.C (W.starProjection x) = β • W.starProjection x := by
  rw [← project_C A W h,hx,map_smul]

theorem project_span (h : ∀ v ∈ W, A.C v ∈ W)
    (hs : Submodule.span ℝ {v : E | ∃ m : ℕ, A.C v = ((m:ℝ)*(m+1)) • v} = ⊤) :
    Submodule.span ℝ {v : E | v ∈ W ∧ ∃ m : ℕ, A.C v = ((m:ℝ)*(m+1)) • v} = W := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hv => hv.1) ?_
  let V := Submodule.span ℝ {v : E | v ∈ W ∧ ∃ m : ℕ, A.C v = ((m:ℝ)*(m+1)) • v}
  have he : ⊤ ≤ V.comap W.starProjection.toLinearMap := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨m,hm⟩
    exact Submodule.subset_span ⟨W.starProjection_apply_mem v,m,project_eigen A W h hm⟩
  intro v hv
  have hp : W.starProjection v ∈ V := he (show v ∈ (⊤ : Submodule ℝ E) from trivial)
  rw [Submodule.starProjection_eq_self_iff.mpr hv] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
