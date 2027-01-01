module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixed

/-! Keep the same cutoff order and constants on a smaller filter.
The stationary table may be replaced by an eventually equal one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Filter Asymptotics
open scoped Topology

variable {ι T : Type*} [NormedAddCommGroup T] {l g : Filter ι} {a : ι → ℝ}

theorem Reserve.weaken {u v : ℕ → ι → T} (h : Reserve g a u) (hl : l ≤ g)
    (he : ∀ B, u B =ᶠ[l] v B) : Reserve l a v := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,h.mono fun B hB => (hB.mono hl).congr' (he B) .rfl⟩

theorem Adjacent.weaken {u : ℕ → ι → T} {z : ι → T}
    (h : Adjacent g a u z) (hl : l ≤ g) : Adjacent l a u z := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with D hD
  obtain ⟨K,hK,hk⟩ := hD
  exact ⟨K,hK,hk.filter_mono hl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ι → E} {f : ι → FormalMultilinearSeries ℝ E E}

theorem Mixed.weaken {α : Type*} {p : ι → α} {X : α → E} {K : α → α}
    (h : Mixed g y a X K p f) (hl : l ≤ g) : Mixed l y a X K p f := by
  obtain ⟨hp,q₀,q₁,h₀,h₁,hf⟩ := h
  exact ⟨hp.filter_mono hl,q₀,q₁,fun R => (h₀ R).mono fun _ he => he.mono hl,
    fun R => (h₁ R).mono fun _ he => he.mono hl,hf.filter_mono hl⟩

theorem BoundedCoeff.weaken [NormedSpace ℝ T] {p : ι → FormalMultilinearSeries ℝ E T}
    (h : BoundedCoeff g p) (hl : l ≤ g) : BoundedCoeff l p := fun i => (h i).mono hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
end
