module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Rotation

/-! # The joint primary sector and its finite degree slice

The larger fixed-energy space accommodates arbitrary residual
translation descendants. Only its intersection with the original
degree level is used as the carrier of a target polarization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E}
    {m : ℕ} {d : ℝ} {x : E} {c : Part}

/-- All primary vectors at the given energy and twice-spin. -/
def isotype (A : Action E) (m : ℕ) (d : ℝ) : Submodule ℝ E where
  carrier := {x | A.Primary d x ∧ A.Spin m x}
  zero_mem' := ⟨A.primary_zero d, by simp [Grading.Action.Spin, Grading.Action.casimir]⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨hx.add hy, ?_⟩
    unfold Grading.Action.Spin at *
    rw [← Grading.Action.casimirMap_apply, map_add, Grading.Action.casimirMap_apply,
      Grading.Action.casimirMap_apply, hx', hy', smul_add]
  smul_mem' := by
    rintro r x ⟨hx,hx'⟩
    refine ⟨hx.smul r, ?_⟩
    unfold Grading.Action.Spin at *
    rw [← Grading.Action.casimirMap_apply, map_smul, Grading.Action.casimirMap_apply,
      hx', smul_comm]

def sector (A : Action E) (U : Submodule ℝ E) (m : ℕ) (d : ℝ) : Submodule ℝ E :=
  U ⊓ isotype A m d

theorem mem_isotype : x ∈ isotype A m d ↔ A.Primary d x ∧ A.Spin m x := Iff.rfl

theorem mem_sector : x ∈ sector A U m d ↔ x ∈ U ∧ A.Primary d x ∧ A.Spin m x :=
  Iff.rfl

theorem isotype_axis (h : A.Law) (i : Fin 3) (hx : x ∈ isotype A m d) :
    A.T i x ∈ isotype A m d := by
  obtain ⟨hp,hs⟩ := mem_isotype.mp hx
  refine ⟨hp.axis h i, ?_⟩
  unfold Grading.Action.Spin at *
  rw [h.casimir_T, hs, map_smul]

theorem sector_finite [FiniteDimensional ℝ U] :
    FiniteDimensional ℝ (sector A U m d) :=
  Submodule.finiteDimensional_of_le (show sector A U m d ≤ U from inf_le_left)

theorem Aligned.restrict {V : Submodule ℝ E} {y : V}
    (h : Aligned J c (y : E)) (hs : ∀ a, ∀ v ∈ V, J a v ∈ V) :
    Aligned (fun a => (J a).restrict (hs a)) c y :=
  ⟨fun he => h.ne (congrArg Subtype.val he), Subtype.ext h.first,
    Subtype.ext h.second, Subtype.ext h.third, Subtype.ext h.diagonal⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
