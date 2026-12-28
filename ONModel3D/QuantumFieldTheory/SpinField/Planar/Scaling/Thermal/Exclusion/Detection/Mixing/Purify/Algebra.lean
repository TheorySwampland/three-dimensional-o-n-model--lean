module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lift.Local

/-! The operators satisfying the square commutation test form a
unital real star algebra. The recovered contraction acts on the
original square with exactly the same norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology
open Detection.Positive (Extension ProductState)

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : Extension G H) {U : H →L[ℝ] H} {V : G →L[ℝ] G}
    {Ω y : H} {δ ε : ℝ}

def localAlgebra : StarSubalgebra ℝ (H →L[ℝ] H) where
  carrier := {U | B.Local U}
  add_mem' := by
    intro U V hU hV W hw x
    rw [add_apply,add_apply,map_add,map_add,hU W hw,hV W hw]
  zero_mem' := by
    intro W _ x
    simp
  mul_mem' := by
    intro U V hU hV W hw x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hV W hw,hU W hw]
  one_mem' := by
    intro W _ x
    rfl
  algebraMap_mem' := by
    intro c W _ x
    rw [Algebra.algebraMap_eq_smul_one,smul_apply,smul_apply,map_smul,map_smul]
    rfl
  star_mem' := by
    intro T hT
    change B.Local (star T)
    rw [ContinuousLinearMap.star_eq_adjoint,← B.exact_of_local hT,B.dual]
    exact B.local_act _

theorem mem_iff :
    U ∈ localAlgebra B ↔ ∃ V : G →L[ℝ] G, B.act V = U :=
  ⟨fun h => ⟨_,B.exact_of_local h⟩,by rintro ⟨V,rfl⟩; exact B.local_act V⟩

theorem compress (h : Comparison (localAlgebra B) Ω y δ) (he : 0 < ε) (hd : δ < ε^2) :
    ∃ V : G →L[ℝ] G, ‖V‖ ≤ 1 ∧ ‖y - B.act V Ω‖ < ε := by
  obtain ⟨U,hU,hu,hv⟩ := h.compress he hd
  obtain ⟨V,rfl⟩ := (mem_iff B).mp hU
  exact ⟨V,(B.norm_act V).symm.trans_le hu,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
