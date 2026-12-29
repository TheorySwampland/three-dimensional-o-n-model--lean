module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Section

/-! # The action of a uniformly bounded operator family on sections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra

open Filter
open scoped Topology

variable {ι : Type*}

abbrev operators (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] :=
  sections (fun i => E i →L[ℂ] E i)

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

def act (T : operators E) : sections E →ₗ[ℂ] sections E where
  toFun x := ⟨fun i => T.val i (x.val i),by
    obtain ⟨c,hc⟩ := T.property
    obtain ⟨d,hd⟩ := x.property
    exact ⟨c*d,fun i => ((T.val i).le_opNorm (x.val i)).trans
      (mul_le_mul (hc i) (hd i) (norm_nonneg _) ((norm_nonneg _).trans (hc i)))⟩⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

@[simp] theorem act_apply (T : operators E) (x : sections E) (i : ι) :
    (act T x).val i = T.val i (x.val i) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra
end
