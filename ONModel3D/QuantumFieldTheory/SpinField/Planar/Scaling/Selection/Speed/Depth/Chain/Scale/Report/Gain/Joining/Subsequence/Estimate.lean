module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Restrict

/-! Transport the last-ring prediction as well as the depth
bounds. The interpolating terms and the layer series stay fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Filter Asymptotics
open scoped Topology

variable {ι E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {l g : Filter ι}
    {y : ι → E} {a : ι → ℝ}
    {raw : ι → FormalMultilinearSeries ℝ E T} {Z W : ι → T}
    {cut : ℕ → ι → T →L[ℝ] T} {layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T}

theorem Estimate.weaken (h : Estimate g a raw Z cut layer) (hl : l ≤ g)
    (he : Z =ᶠ[l] W) : Estimate l a raw W cut layer := by
  refine ⟨h.bounded.weaken hl,fun B => (h.continuous B).mono hl,h.stationary.weaken hl ?_,
    fun i => (h.exterior i).weaken hl (fun _ => .rfl),?_,
    fun B i => (h.adjacent B i).weaken hl⟩
  · intro B
    filter_upwards [he] with i hi
    rw [hi]
  intro B
  obtain ⟨C,hC⟩ := h.growth B
  exact ⟨C,hC.mono fun _ hD i ε hε => (hD i ε hε).mono hl⟩

theorem Prediction.weaken (h : Prediction g y a Z cut layer) (hl : l ≤ g)
    (he : Z =ᶠ[l] W) : Prediction l y a W cut layer := by
  intro B
  obtain ⟨C,c,hc,hD⟩ := h B
  refine ⟨C,c,hc,?_⟩
  filter_upwards [hD] with D h
  obtain ⟨u,hu,hm⟩ := h
  refine ⟨u,(hu.mono hl).congr' ?_ .rfl,fun A => (hm A).mono fun _ hA => hA.mono hl⟩
  filter_upwards [he] with i hi
  rw [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
end
