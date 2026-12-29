module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Compress

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer

open Filter Finset
open Scaling.Equator.Loop.Time.Light
open scoped ComplexInnerProductSpace

variable {ι : Type} [DecidableEq ι] (Y Z : ι → Region)
    (D : Ultra.Flow Wave.Layer) (V : Ultrafilter Index)

/-- The resampling identity on the layer uses only equal-time
multiplication for the disjoint pieces. -/
def multiplies : Prop :=
  ∀ (j : ι) (S : Finset ι), j ∉ S →
    D.compress V (joint Y Z (insert j S)) =
      D.compress V (localOp Y Z j) * D.compress V (joint Y Z S)

theorem multiplies_of_local
    (hl : ∀ (j : ι) (S : Finset ι), j ∉ S →
      D.Local V (localOp Y Z j) (joint Y Z S)) :
    multiplies Y Z D V :=
  fun j S hj => D.compress_product V (hl j S hj) (.of_forall (joint_insert Y Z hj))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : H →ₗᵢ[ℂ] D.regular V) (L : H →L[ℂ] H)
    (hm : multiplies Y Z D V)
    (ht : ∀ j, ∃ B : H →L[ℂ] H, Commute L B ∧
      ∀ x, D.compress V (localOp Y Z j) (I x) = I (B x))

include hm ht

omit [CompleteSpace H] in
theorem move (S : Finset ι) (x : H) :
    ∃ y : H, D.compress V (joint Y Z S) (I x) = I y ∧
      D.compress V (joint Y Z S) (I (L x)) = I (L y) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [D.compress_one V (joint Y Z ∅) (.of_forall (joint_empty Y Z))]
    exact ⟨x,rfl,rfl⟩
  | @insert j S hj ih =>
    obtain ⟨y,hy,hly⟩ := ih
    obtain ⟨B,hb,hb'⟩ := ht j
    refine ⟨B y, ?_, ?_⟩
    · rw [hm j S hj,mul_apply_eq_comp,hy,hb']
    · have h : L (B y) = B (L y) := DFunLike.congr_fun hb.eq y
      rw [hm j S hj,mul_apply_eq_comp,hly,hb',h]

/-- Move the self-adjoint thin reading from the right endpoint to
the left through the entire product of single compressions. -/
theorem identity (S : Finset ι) (hL : IsSelfAdjoint L) (Ω η ξ : H)
    (h₁ : L Ω = η) (h₂ : L η = ξ) :
    ⟪(I η).val,Ultra.operator V (joint Y Z S) (I η).val⟫ =
      ⟪(I ξ).val,Ultra.operator V (joint Y Z S) (I Ω).val⟫ := by
  obtain ⟨y,hy,hly⟩ := move Y Z D V I L hm ht S Ω
  rw [h₁] at hly
  have hc (x z : H) : ⟪(I x).val,Ultra.operator V (joint Y Z S) (I z).val⟫ =
      ⟪I x,D.compress V (joint Y Z S) (I z)⟫ := by
    rw [D.compress_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [hc,hc,hly,hy,I.inner_map_map,I.inner_map_map,
    ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    show star L = L from hL,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer
end
