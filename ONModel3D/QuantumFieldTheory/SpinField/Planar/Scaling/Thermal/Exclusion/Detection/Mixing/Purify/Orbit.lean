module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Defect
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! The closed set of images of the reference vector by local
contractions is convex. A nearest point provides a supporting linear
functional, including when the orbit itself is not closed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : StarSubalgebra ℝ (E →L[ℝ] E)} {U V : E →L[ℝ] E} {t : ℝ}
    {x y z Ω : E}

def orbit (A : StarSubalgebra ℝ (E →L[ℝ] E)) (x : E) : Submodule ℝ E where
  carrier := {z | ∃ U ∈ A, U x = z}
  zero_mem' := ⟨0,zero_mem A,rfl⟩
  add_mem' := by
    rintro _ _ ⟨U,hU,rfl⟩ ⟨V,hV,rfl⟩
    exact ⟨U+V,add_mem hU hV,rfl⟩
  smul_mem' := by
    rintro c _ ⟨U,hU,rfl⟩
    exact ⟨c • U,A.smul_mem hU c,rfl⟩

def disk (A : StarSubalgebra ℝ (E →L[ℝ] E)) (Ω : E) : Set E :=
  {z | ∃ U ∈ A, ‖U‖ ≤ 1 ∧ U Ω = z}

theorem disk_zero (A : StarSubalgebra ℝ (E →L[ℝ] E)) (Ω : E) :
    0 ∈ disk A Ω :=
  ⟨0,zero_mem A,by simp,rfl⟩

theorem convex_disk (A : StarSubalgebra ℝ (E →L[ℝ] E)) (Ω : E) :
    Convex ℝ (disk A Ω) := by
  rintro _ ⟨U,hU,hu,rfl⟩ _ ⟨V,hV,hv,rfl⟩ a b ha hb he
  refine ⟨a • U + b • V,add_mem (A.smul_mem hU a) (A.smul_mem hV b),?_,rfl⟩
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_of_le_one_right ha hu)
    (mul_le_of_le_one_right hb hv)).trans_eq he

def Supports (A : StarSubalgebra ℝ (E →L[ℝ] E)) (Ω z x : E) :=
  ∀ U ∈ A, ‖U‖ ≤ 1 → ⟪z,U Ω⟫_ℝ ≤ ⟪z,x⟫_ℝ

theorem nearest (A : StarSubalgebra ℝ (E →L[ℝ] E)) (Ω y : E) :
    ∃ x ∈ closure (disk A Ω), Supports A Ω (y-x) x := by
  have hn : (closure (disk A Ω)).Nonempty := ⟨0,subset_closure (disk_zero A Ω)⟩
  have hc := (convex_disk A Ω).closure
  obtain ⟨x,hx,hm⟩ := exists_norm_eq_iInf_of_complete_convex hn
    isClosed_closure.isComplete hc y
  refine ⟨x,hx,fun U hU hu => ?_⟩
  have he := (norm_eq_iInf_iff_real_inner_le_zero hc hx).mp hm (U Ω)
    (subset_closure ⟨U,hU,hu,rfl⟩)
  rwa [inner_sub_right,sub_nonpos] at he

theorem Supports.nonneg (h : Supports A Ω z x) : 0 ≤ ⟪z,x⟫_ℝ := by
  simpa using h 0 (zero_mem A) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
