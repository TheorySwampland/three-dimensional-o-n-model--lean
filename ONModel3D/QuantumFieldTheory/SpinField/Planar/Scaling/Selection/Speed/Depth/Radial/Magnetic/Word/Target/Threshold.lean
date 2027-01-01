module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Sources

/-! Increase the common lower cutoff after both physical readings and
the costs of the reference pairs have been estimated. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Network Reference
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype κ] [DecidableEq κ] [Fintype A] [MeasurableSpace A] {a : ℕ} {K : Channel a A}
    {mark : Fin 2 → A → ℝ} {Y : ℕ → Signal.Mark → ℕ × Finset Site}
    {q : ℕ → ℤ → Letters A} {l : Filter ℕ} {F : Flow.Frame κ} {b : Book κ}
    {P : ℕ → ℝ} {N : ℕ → ℕ} {R : ℕ → F.Tone → ℝ} {ε C D B L c : ℝ}

theorem Endpoints.later (h : Endpoints K Y mark q l F b P N R ε C B L c) (hle : C ≤ D) :
    Endpoints K Y mark q l F b P N R ε D B L c := by
  filter_upwards [h] with s hs t ht
  obtain ⟨v,hv,hr⟩ := hs t ht
  refine ⟨v,hv,?_⟩
  intro j hj
  obtain ⟨h₀,h₁⟩ := Finset.mem_Icc.mp hj
  exact hr j (Finset.mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) hle).trans h₀,h₁⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
