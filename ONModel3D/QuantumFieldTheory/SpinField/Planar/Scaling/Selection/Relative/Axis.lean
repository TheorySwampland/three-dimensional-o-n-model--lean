module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Axis.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Axis.Reflection

/-! Obtain the constant positive metric and reciprocity in all
stationary jets from the same axis experiment. Ordinary magnetic
words separate the insertion vectors. The two-point equation is
tested only after taking each finite jet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Module
open scoped RealInnerProductSpace

variable {A ι X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {D : Detector A X} {p : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem Experiment.axis (h : Experiment K b D p q)
    (v : ι → Y) (word : (↥D.sites → A) → Y)
    (ha : h.Normalized) (ht : h.Tested v word)
    (hx : Axial q p (force K b D p) h.zero (fun i j => ⟪v i,v j⟫)) :
    ∃ G : X →L[ℝ] X →L[ℝ] ℝ, (∀ u : X, u ≠ 0 → 0 < G u u) ∧
      Balanced K q p (force K b D p) h.zero (fun i j => G (b j) (b i)) := by
  obtain ⟨G,hG,he⟩ := h.reflect v word ha ht
  refine ⟨G,hG,?_⟩
  simp only [he]
  exact hx.balanced h.carries h.flat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
