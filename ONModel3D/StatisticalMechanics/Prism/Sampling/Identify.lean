module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Compact
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Spectral
public import ONModel3D.StatisticalMechanics.Prism.Sampling.WaveLimit

/-! Identification of the limiting half-integer samples in
prism/sampling.md, lines 95–99, by uniqueness of the odd series. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology

variable {r : ℕ → ℕ} {B : ℕ → ℝ} {C M R ε : ℝ} {w : ℕ → ℝ → ℂ} {a : ℕ → ℂ}

theorem WaveBounds.identify (h : WaveBounds r B C M R w a) {v : ℝ → ℂ}
    (hv : Continuous v) (hs : HasCompactSupport v) (hb : tsupport v ⊆ Set.Icc (-ε) ε)
    (ht : ∀ t, Tendsto (fun n => w n t) atTop (𝓝 (v t))) (k : ℕ) :
    a k = laplace v (halfIndex k) := by
  have he (x : ℝ) : oddSeries a x = oddSeries (fun j => laplace v (halfIndex j)) x := by
    have hl := Sampling.tendsto_wave h.nonneg
      (h.regular.mono fun _ hn => ⟨hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1⟩) hv hs ht x
    exact (tendsto_nhds_unique (h.tendsto_wave x) hl).trans (wave_eq_oddSeries hv hs hb x)
  have hm : 0 ≤ ∫ t, ‖v t‖ := integral_nonneg fun _ => norm_nonneg _
  exact congrFun (eq_of_oddSeries_eq h.scale h.radius h.coefficient hm (Real.exp_pos _).le
    (norm_compact_moment_le hv hs hb) he) k

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
