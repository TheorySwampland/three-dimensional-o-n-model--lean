module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Unite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Endpoint

/-! Make the mark from the actual pairing matrix and express the returns as a matrix of ordinary marked readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped Ring InnerProductSpace

variable {κ ι E P : Type*} [Fintype κ] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (u : P → E) (c d : κ → P)

def gram : (κ → ℝ) →L[ℝ] κ → ℝ := (probe (u ∘ d)).comp (synth (u ∘ c))

def scene : Mark E (κ → ℝ) :=
  ⟨T,(synth (u ∘ c)).comp (gram u c d)⁻¹ʳ,probe (u ∘ d)⟩

theorem scene_chain (n : ℕ) :
    (scene T u c d).chain n = Renew.marked T
      (Renew.remainder (synth (u ∘ c)) (probe (u ∘ d)) (gram u c d)⁻¹ʳ) n := by
  rw [Mark.chain_eq]
  rfl

variable (x : ι → P) (w : ι → ℝ)

theorem scene_entries (n : ℕ) :
    (scene T u c d).entries (weighted (u ∘ x) w)
      ((scene T u c d).g.prod (probe (u ∘ x))) n =
    (unpack κ ι).toContinuousLinearMap.comp
      ((((probe (u ∘ Sum.elim d x)).comp ((scene T u c d).chain n)).comp
        (synth (u ∘ Sum.elim c x))).comp (pack (gram u c d)⁻¹ʳ w)) := by
  change (((probe (u ∘ d)).prod (probe (u ∘ x))).comp _).comp
    (((synth (u ∘ c)).comp (gram u c d)⁻¹ʳ).coprod (weighted (u ∘ x) w)) = _
  rw [combine_output,combine_input]
  rfl

theorem scene_ground :
    ((scene T u c d).g.prod (probe (u ∘ x))).comp (weighted (u ∘ x) w) =
    (unpack κ ι).toContinuousLinearMap.comp
      (((probe (u ∘ Sum.elim d x)).comp (synth (u ∘ x))).comp (diagonal w)) := by
  change ((probe (u ∘ d)).prod (probe (u ∘ x))).comp _ = _
  rw [combine_output]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
