module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Estimate

/-! A new stationary sequence only converges on the subfilter.
Complete it off the image before using the positive-law comparison. -/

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

theorem StationaryReadings.subsequence (hr : StationaryReadings l h Z w read step raw u)
    (hl : l ≤ atTop) (hs : map σ atTop ≤ l)
    (h₀ : h 0 = 0) (he : ∀ᶠ x in 𝓝 0, p x = 0 → h x = 0) :
    StationaryReadings (map σ atTop) p Z w read step raw u := by
  intro x hx hp
  have ht : ∀ᶠ n in map σ atTop, h (x n) = 0 :=
    hp.mp (hx.eventually he)
  obtain ⟨y,hy,hz,heq⟩ :=
    Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.extend h₀ hx ht
  obtain ⟨a,q,M,cut,layer,hM,ha,hq,hm,hp'⟩ :=
    hr y (hy.mono_left hl) (hz.filter_mono hl)
  have hZ : Z ∘ y =ᶠ[map σ atTop] Z ∘ x := heq.fun_comp Z
  exact ⟨a,q,M,cut,layer,hM,ha.mono_left hs,hq.weaken hs,hm.weaken hs hZ,
    hp'.weaken hs hZ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
