module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level

/-! The same coefficient arrays work after changing the real
stationary test germ and restricting the visit. Formal contact
continues to be tested against the original drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Module
open scoped Topology

variable {X H U V Λ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedAddCommGroup U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {h : X → H} {p : X → U}
    {Z : X → V} {w : ℕ → ℝ} {read : Λ → X} {step : Λ → Λ}
    {raw : ℕ → FormalMultilinearSeries ℝ X V} {u : ℕ → FormalMultilinearSeries ℝ X X}
    {l : Filter ℕ} {σ : ℕ → ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ X]
    {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}

theorem Observations.subsequence (hr : Observations l b F w h Z read step raw u)
    (hl : l ≤ atTop) (hs : map σ atTop ≤ l)
    (h₀ : h 0 = 0) (he : ∀ᶠ x in 𝓝 0, p x = 0 → h x = 0) :
    Observations (map σ atTop) b F w p Z read step raw u := by
  refine ⟨hr.bounded.weaken hs,fun i d => (hr.drift i d).mono_left hs,?_,
    hr.positive.subsequence hl hs h₀ he⟩
  intro c v hc hc₀ a ha hrep m hm
  obtain ⟨t,ht,hk⟩ := hr.finite c v hc hc₀ a ha hrep m hm
  exact ⟨t,ht,fun k hk' => (hk k hk').mono_left hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
