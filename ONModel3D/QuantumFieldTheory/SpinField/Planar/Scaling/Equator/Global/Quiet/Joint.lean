module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Distribution

/-! Use the pushforward of the actual joint test as the ratio law.
No approximation by observations at individual ratios is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop

variable {S : Finset Sweep.Site → ℝ}
    {M T q : ℝ} {n : ℕ} {t v : ℕ → ℝ} {J : ℝ → ℝ} {K : ℕ → ℕ → ℝ → ℝ}
    {η : ℝ × ℝ → ℝ} {hw : Weight η} {hn : 0 ≤ η}

/-- The joint vacuum reading uses only positive-length base arcs. -/
def vacuum (J : ℝ → ℝ) (K : ℕ → ℕ → ℝ → ℝ) (η : ℝ × ℝ → ℝ)
    (m : ℕ) (z : ℝ × ℝ) : ℝ :=
  η z * field J K m (Ratio.radius z)

theorem joint_integrable {g : ℝ → ℝ}
    (hg : Integrable g (Probe.distribution hw hn).toMeasure) :
    Integrable (fun z => η z * g (Ratio.radius z)) := by
  rw [Probe.distribution, ProbabilityMeasure.toMeasure_map] at hg
  have h := (integrable_map_measure hg.aestronglyMeasurable
    Probe.radius_measurable.aemeasurable).mp hg
  change Integrable (g ∘ Ratio.radius) (volume.withDensity (fun z => ENNReal.ofReal (η z))) at h
  rw [integrable_withDensity_iff_integrable_smul' hw.smooth.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, Function.comp_def] using h

namespace Transfer

theorem vacuum_limit (h : Transfer S (Probe.distribution hw hn) T n t J K)
    (hs : StripEntropy S M) (ha : tsupport η ⊆ patch)
    (hx : Probe.Costs S (Probe.distribution hw hn) t T n) (hm : 0 < Ratio.mass T n)
    (hp : Aligned (middle S (Probe.distribution hw hn) T n t)
      (fun i => Ratio.mass T n * (2 * v i))) (hv : Tendsto v atTop (𝓝 q)) :
    (∀ᶠ m in atTop, Integrable (vacuum J K η m)) ∧
      Tendsto (fun m => ∫ z, vacuum J K η m z) atTop (𝓝 (2*q)) := by
  have hρ := Probe.supported hw hn (fun _ hz => Ratio.radius_mem (ha hz)) measurableSet_Ioo
  refine ⟨h.integrable.mono fun _ hi => joint_integrable hi, ?_⟩
  exact (h.average hs hρ hx hm hp hv).congr' (h.integrable.mono fun _ hi =>
    Probe.transfer hw hn hi)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
