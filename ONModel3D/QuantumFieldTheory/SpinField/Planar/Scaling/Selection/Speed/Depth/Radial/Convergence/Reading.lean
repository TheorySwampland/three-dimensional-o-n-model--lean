module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate

/-! Continuous readouts of an observation recover the actual probe law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

private theorem observation_limit {α V : Type*} [TopologicalSpace V] {l : Filter α}
    {Z : α → V} {z : V} {X : α → ℝ} {F : V → ℝ}
    (hz : Tendsto Z l (𝓝 z)) (hF : ContinuousAt F z)
    (herror : Tendsto (fun n => X n - F (Z n)) l (𝓝 0)) :
    Tendsto X l (𝓝 (F z)) := by
  have ht : Tendsto F (𝓝 z) (𝓝 (F z)) := hF
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using herror.add (ht.comp hz)

variable {V : Type*} [TopologicalSpace V] {Z : ℕ → V} {z : V}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {s₀ ℓ : ℝ}

/-- Any fixed separating family of approximate continuous readouts
determines the probe law on late sequences. -/
theorem identify_of_tests (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hℓ : 0 < ℓ) (hQ : Q ∈ clusterLaws ν S p)
    (hz : Tendsto Z (visit ν S p Q s₀ ℓ) (𝓝 z))
    (hvisit : (visit ν S p Q s₀ ℓ).NeBot) {I : Type*} (D : I → Separate.Test)
    (hsep : ∀ P ∈ clusterLaws ν S p,
      (∀ j, Separate.read (D j) P = Separate.read (D j) Q) → P = Q)
    (hobs : ∀ j, ∃ F : V → ℝ, ContinuousAt F z ∧
      Tendsto (fun n => measurement ν S p (D j) (mesh s₀ ℓ n) - F (Z n)) atTop (𝓝 0))
    (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) (hza : Tendsto (Z ∘ a) atTop (𝓝 z)) :
    Tendsto (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (a j))) atTop (𝓝 Q) := by
  let := hvisit
  have hm := vanishing_mesh s₀ hℓ
  have hQlimit := probe_visit_limit hν hS hp hm hQ
  refine tendsto_of_subseq_tendsto fun b hb => ?_
  obtain ⟨k, P, hk, hP, _⟩ := probe_extract hν hS hp (hm.comp (ha.comp hb))
  let c := a ∘ b ∘ k
  have hc : Tendsto c atTop atTop := ha.comp (hb.comp hk.tendsto_atTop)
  have hZc : Tendsto (Z ∘ c) atTop (𝓝 z) := hza.comp (hb.comp hk.tendsto_atTop)
  have hPc : P ∈ clusterLaws ν S p := ⟨mesh s₀ ℓ ∘ c, hm.comp hc, hP.1⟩
  have he : P = Q := hsep P hPc fun j => by
    obtain ⟨F, hF, herror⟩ := hobs j
    have hQobs := observation_limit hz hF (herror.mono_left inf_le_left)
    have hPobs := observation_limit hZc hF (herror.comp hc)
    exact (tendsto_nhds_unique (Separate.sync hP (D j)) hPobs).trans
      (tendsto_nhds_unique hQobs (Separate.sync hQlimit (D j)))
  exact ⟨k, he ▸ hP.1⟩

/-- If all separated magnetic readings have approximate continuous
readouts, the observation identifies the original probe limit. -/
theorem identify (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hℓ : 0 < ℓ) (hQ : Q ∈ clusterLaws ν S p)
    (hz : Tendsto Z (visit ν S p Q s₀ ℓ) (𝓝 z))
    (hvisit : (visit ν S p Q s₀ ℓ).NeBot)
    (hobs : ∀ i : Separate.Test, ∃ F : V → ℝ, ContinuousAt F z ∧
      Tendsto (fun n => measurement ν S p i (mesh s₀ ℓ n) - F (Z n)) atTop (𝓝 0))
    (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) (hza : Tendsto (Z ∘ a) atTop (𝓝 z)) :
    Tendsto (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (a j))) atTop (𝓝 Q) :=
  identify_of_tests hν hS hp hℓ hQ hz hvisit id
    (fun _ hP => Separate.eq hν hS hp hP hQ) hobs a ha hza

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence
end
