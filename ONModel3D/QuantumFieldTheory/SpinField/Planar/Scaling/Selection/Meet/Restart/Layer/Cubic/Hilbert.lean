module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Definition

/-! The centered symmetry projection extends to the ambient
Hilbert space and preserves every cube of support. It commutes
with localization and therefore also with the individual slices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic

open Reference Reading Reading.Orbit MeasureTheory Finset Filter LocalTest
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A Γ : Type} [Group Γ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} (U : Cubic Γ K q)
    [Nonempty A] (hk : K.push q = q)
open Reading.Orbit renaming weight → stageWeight
variable [Fintype Γ]

def projection : Hilbert q →L[ℝ] Hilbert q :=
  ((Fintype.card Γ:ℝ)⁻¹ • ∑ g, U.operator g) -
    (source hk).law.smulRight (Hilbert.tests q).one

theorem projection_apply (f : Hilbert q) :
    U.projection hk f = (Fintype.card Γ:ℝ)⁻¹ • (∑ g, U.operator g f) -
      (source hk).law f • (Hilbert.tests q).one := by
  rw [projection,_root_.sub_apply,_root_.smul_apply,_root_.sum_apply]
  rfl

theorem projection_localize (n : ℕ) (f : Hilbert q) :
    (source hk).localize (cubes.box n) (U.projection hk f) =
      U.projection hk ((source hk).localize (cubes.box n) f) := by
  simp only [U.projection_apply,map_sub,map_smul,map_sum,U.operator_localize,
    Sample.localize_law,localize_one]

theorem projection_slice (j : ℕ) (f : Hilbert q) :
    (source hk).slice cubes j (U.projection hk f) =
      U.projection hk ((source hk).slice cubes j f) := by
  cases j with
  | zero => exact U.projection_localize hk 0 f
  | succ j => simp only [Sample.slice,_root_.sub_apply,U.projection_localize,map_sub]

variable {hk} (e : Estimates hk)

theorem lift (x : regular hk) :
    (U.I hk (U.C e x)).val = U.projection hk x.val := by
  rw [U.project,U.reynolds_apply,U.projection_apply,Submodule.coe_sub,
    Submodule.coe_smul_of_tower,Submodule.coe_sum]
  rfl

theorem continuous_extension :
    ∃ T : Hilbert q →L[ℝ] Hilbert q, ∀ h : regular hk, (U.I hk (U.C e h)).val = T h.val :=
  ⟨U.projection hk,U.lift e⟩

include e in
theorem projection_fixed (x : U.Sym hk) :
    U.projection hk (U.I hk x).val = (U.I hk x).val := by
  rw [← U.lift e,U.project_of_mem e (U.I hk x) x.property]

theorem supported {n : ℕ} {x : regular hk} (hx : Insertion.Supported (box n) x) :
    Insertion.Supported (box n) (U.I hk (U.C e x)) := by
  change (source hk).localize (box n) _ = _
  rw [U.lift]
  have he : cubes.box (n+1) = box n := rfl
  have hm := U.projection_localize hk (n+1) x.val
  rw [he,hx] at hm
  exact hm

include e in
theorem localize_mem (n : ℕ) (x : U.Sym hk) :
    ∃ y : U.Sym hk, (U.I hk y).val = (source hk).localize (cubes.box n) (U.I hk x).val := by
  let a : regular hk := ⟨_,supported_regular hk ((source hk).localize_large
    (Subset.refl (cubes.box n)) (U.I hk x).val)⟩
  refine ⟨U.C e a,?_⟩
  rw [U.lift]
  change U.projection hk ((source hk).localize (cubes.box n) (U.I hk x).val) = _
  rw [← U.projection_localize,U.projection_fixed e]

include e in
theorem slice_mem (j : ℕ) (x : U.Sym hk) :
    ∃ y : U.Sym hk, (U.I hk y).val = (source hk).slice cubes j (U.I hk x).val := by
  cases j with
  | zero => exact U.localize_mem e 0 x
  | succ j =>
    obtain ⟨a,ha⟩ := U.localize_mem e (j+1) x
    obtain ⟨b,hb⟩ := U.localize_mem e j x
    exact ⟨a-b,congrArg₂ (· - ·) ha hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic
end
