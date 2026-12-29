module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Probe

/-! Every probe-normalized cluster law occurs along arbitrarily late
indices of the chosen logarithmic mesh. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {ℓ β : ℝ}

theorem recurrent (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing)) (s₀ : ℝ) :
    (visit ν S p Q s₀ ℓ).NeBot := by
  obtain ⟨a, ha, haQ⟩ := hQ
  have hL := probe_limit_of_tendsto hν hS hp ha haQ
  obtain ⟨b, hb, hshift⟩ := Speed.shift s₀ hℓ hβ hH hv a ha
  have hread (i : Separate.Test) :
      Tendsto (fun n => measurement ν S p i (mesh s₀ ℓ (b n))) atTop (𝓝 (Separate.read i Q)) := by
    have hstart : Tendsto (fun n => measurement ν S p i (a n)) atTop (𝓝 (Separate.read i Q)) :=
      Separate.sync hL i
    simpa only [sub_sub_cancel, sub_zero] using hstart.sub (hshift i)
  have hm := vanishing_mesh s₀ hℓ
  obtain ⟨k, P, hk, hP, _⟩ := probe_extract hν hS hp (hm.comp hb)
  have hk' := hb.comp hk.tendsto_atTop
  have hcl : P ∈ clusterLaws ν S p := ⟨mesh s₀ ℓ ∘ b ∘ k, hm.comp hk', hP.1⟩
  have hPQ : P = Q := Separate.eq hν hS hp hcl ⟨a, ha, haQ⟩ fun i =>
    tendsto_nhds_unique (Separate.sync hP i) ((hread i).comp hk.tendsto_atTop)
  have hvisit := (tendsto_probe_visit_iff hν hS hp hm).mpr ⟨hk', hPQ ▸ hP⟩
  exact hvisit.neBot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
