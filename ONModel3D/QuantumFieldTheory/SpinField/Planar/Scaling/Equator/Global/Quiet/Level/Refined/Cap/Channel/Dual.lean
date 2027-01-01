module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Map
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Complex.Basic

/-! A real Gram identity transports real and imaginary parts of a Hilbert-space row. A radial row transported back has genuinely real readings on the complex test family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel

open scoped InnerProductSpace
open Stress.Shear.Net
variable {ι E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : ι → H} {v : ι → E}
    (h : ∀ i j, ⟪u i,u j⟫_ℂ = (⟪v i,v j⟫_ℝ : ℂ))

attribute [local instance] InnerProductSpace.complexToReal

include h

theorem real_gram (i j : ι) : ⟪u i,u j⟫_ℝ = ⟪v i,v j⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ,h]
  rfl

theorem real_support (i : ι) {z : H}
    (hz : z ∈ (Submodule.span ℝ (Set.range u)).topologicalClosure) :
    (⟪u i,z⟫_ℂ).im = 0 := by
  let F := Complex.imCLM.comp ((innerSL ℂ (u i)).restrictScalars ℝ)
  have hh : (Submodule.span ℝ (Set.range u)).topologicalClosure ≤ F.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) F.isClosed_ker
    rintro _ ⟨j,rfl⟩
    change (⟪u i,u j⟫_ℂ).im = 0
    rw [h,Complex.ofReal_im]
  exact hh hz

variable [CompleteSpace H] [CompleteSpace E]

theorem reverse (y : E) :
    ∃ z : H, ∀ i, ⟪z,u i⟫_ℂ = (⟪y,v i⟫_ℝ : ℂ) := by
  let L := (Submodule.span ℝ (Set.range u)).topologicalClosure
  have hc : IsClosed (L : Set H) := isClosed_closure
  let : CompleteSpace L := hc.completeSpace_coe
  let V : L →L[ℝ] E := Packet.linear (f := u) rfl v
  let a : ι → L := fun i =>
    ⟨u i,Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))⟩
  have hv (i) : V (a i) = v i :=
    Packet.single (V := v) (f := u) (g := u) rfl (fun _ _ => rfl) (fun k l => (real_gram h k l).symm)
      (a i) i rfl
  let z := V.adjoint y
  refine ⟨z.val,fun i => ?_⟩
  have he : ⟪z.val,u i⟫_ℝ = ⟪y,v i⟫_ℝ := by
    change ⟪V.adjoint y,a i⟫_ℝ = _
    rw [ContinuousLinearMap.adjoint_inner_left,hv]
  have hm : (⟪u i,z.val⟫_ℂ).im = 0 := real_support h i z.property
  rw [← inner_conj_symm,Complex.conj_im] at hm
  apply Complex.ext
  · rw [Complex.ofReal_re,← he,real_inner_eq_re_inner ℂ]
    rfl
  rw [Complex.ofReal_im]
  exact neg_eq_zero.mp hm

theorem forward (z : H) :
    ∃ y : E, ∀ i, (⟪z,u i⟫_ℂ).re = ⟪y,v i⟫_ℝ := by
  let L := (Submodule.span ℝ (Set.range v)).topologicalClosure
  have hc : IsClosed (L : Set E) := isClosed_closure
  let : CompleteSpace L := hc.completeSpace_coe
  let V : L →L[ℝ] H := Packet.linear (f := v) rfl u
  let a : ι → L := fun i =>
    ⟨v i,Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))⟩
  have hv (i) : V (a i) = u i :=
    Packet.single (V := u) (f := v) (g := v) rfl (fun _ _ => rfl) (real_gram h) (a i) i rfl
  refine ⟨(V.adjoint z).val,fun i => ?_⟩
  change _ = ⟪V.adjoint z,a i⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left,hv,real_inner_eq_re_inner ℂ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel
end
