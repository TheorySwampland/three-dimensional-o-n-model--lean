module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Uniform

/-! Use one coefficient bound for the two original charts and the transported strong chart. This preserves the actual samples made before transport. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type} [Fintype ι] {π : E → ι → ℝ}
    {B B' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}

theorem PricedCurve.grow {f : (ι → ℝ) → F} {γ : ℝ → ι → ℝ}
    {A C : ℝ} (h : PricedCurve B B' f A γ) (hA : 0 ≤ A) (hc : A ≤ C) :
    PricedCurve B B' f C γ := by
  intro j
  have hl := pow_le_pow_left₀ hA hc (j+1)
  exact ⟨(h j).1.trans hl,(h j).2.1.trans hl,(h j).2.2.trans hl⟩

theorem triple_price {f : (ι → ℝ) → F} {g : (ι → ℝ) → G} {u : (ι → ℝ) → H}
    (hB : AnalyticAt ℝ B 0) (hB' : AnalyticAt ℝ B' 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hu : AnalyticAt ℝ u 0)
    (hπ : AnalyticAt ℝ π 0) (h₀ : π 0 = 0) :
    ∃ C ≥ (1:ℝ), ∀ v : E, ‖v‖ ≤ 1 →
      let γ := fun t : ℝ => π (t • v)
      PricedCurve B B' f C γ ∧ PricedCurve B B' g C γ ∧ PricedCurve B B' u C γ := by
  obtain ⟨A,hA,h⟩ := uniform_price hB hB' hf hπ h₀
  obtain ⟨D,hD,k⟩ := uniform_price hB hB' hg hπ h₀
  obtain ⟨L,hL,t⟩ := uniform_price hB hB' hu hπ h₀
  refine ⟨max A (max D L),hA.trans (le_max_left _ _),?_⟩
  intro v hv
  exact ⟨(h v hv).grow (zero_le_one.trans hA) (le_max_left _ _),
    (k v hv).grow (zero_le_one.trans hD) ((le_max_left _ _).trans (le_max_right _ _)),
    (t v hv).grow (zero_le_one.trans hL) ((le_max_right _ _).trans (le_max_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual
end
