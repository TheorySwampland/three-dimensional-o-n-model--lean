module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Modulo

/-! The bounds for the same coefficient arrays restrict in
both the time coordinate and the uniform displacement test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Asymptotics Meet Series
open scoped Classical Topology

variable {ι X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l g : Filter ι} {w : ι → ℝ}

theorem Move.Adjacent.weaken {x : ℕ → X} {p : Family ℕ X E}
    {a : ℕ → ℝ} {e b : Filter ℕ}
    (h : Move.Adjacent b a x p) (he : e ≤ b) : Move.Adjacent e a x p :=
  fun N => (h N).mono fun _ hm => hm.mono he

theorem Move.Translates.weaken {x : ι → X} {p q : Family ι X E}
    (h : Move.Translates g w x p q) (hl : l ≤ g) : Move.Translates l w x p q :=
  fun k N => (h k N).mono fun _ hm => hm.mono (Filter.prod_mono_left _ hl)

theorem Series.Modulo.weaken {f : Family ι E X} {p q : Family ι E F}
    (h : Modulo g w f p q) (hl : l ≤ g) : Modulo l w f p q := by
  obtain ⟨A,hA,hc⟩ := h
  exact ⟨A,hA.weaken hl,fun n N => (hc n N).mono (Filter.prod_mono_left _ hl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
