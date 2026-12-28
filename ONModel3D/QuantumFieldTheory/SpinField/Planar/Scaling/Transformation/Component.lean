module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! Projecting a spin test preserves compact support and exclusion of a pole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+}

theorem tsupport_projectTest_subset (i : Fin N) (f : SpinTest N) :
    tsupport ⇑(projectTest i f) ⊆ tsupport ⇑f :=
  tsupport_comp_subset (g := fun x : SpinSpace N => x i) rfl f

theorem hasCompactSupport_projectTest {f : SpinTest N} (hf : HasCompactSupport ⇑f) (i : Fin N) :
    HasCompactSupport ⇑(projectTest i f) :=
  hf.comp_left (g := fun x : SpinSpace N => x i) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
