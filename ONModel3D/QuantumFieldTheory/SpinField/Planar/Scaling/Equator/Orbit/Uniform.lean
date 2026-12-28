module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Convergence on compact time windows about one realizing sequence.
The observables may include arbitrary mixed moments, without support
or separation restrictions on the vector tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η : FieldLaw 2} {a b : ℕ → Spacing} {u : ℕ → Spacing} {r : Spacing}

open Selection.Speed (spacing)

variable {t : ℕ → ℝ} {B : Set ℝ}

private theorem on_window {E : Type*} [UniformSpace E]
    (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    (hB : IsCompact B) {F : Spacing → FieldLaw 2 → E} (G : ℝ → ℝ → E)
    (hc : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ clusterLaws ν S p))
    (h : ∀ {k : ℕ → ℕ} {s : ℕ → ℝ} {d : ℝ}, Tendsto k atTop atTop →
      Tendsto s atTop (𝓝 d) →
      Tendsto (fun j => G (t (k j)) (s j)) atTop (𝓝 (F (spacing d) μ))) :
    TendstoUniformlyOn (fun j => G (t j)) (fun d => F (spacing d) μ) atTop B := by
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hd : Continuous spacing := (Real.continuous_exp.comp continuous_neg).subtype_mk _
  have hm : ∀ d, (spacing d, μ) ∈ Set.univ ×ˢ clusterLaws ν S p :=
    fun _ => ⟨Set.mem_univ _, spacing ∘ t, ha, hY⟩
  have hf := hc.comp_continuous (hd.prodMk continuous_const) hm
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hB).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro d _
  apply tendsto_of_seq_tendsto
  intro z hz
  have hs := hz.snd.mono_right nhdsWithin_le_nhds
  exact (((hf.tendsto d).comp hs).prodMk_nhds (h hz.fst hs)).mono_right (nhds_le_uniformity _)

/-- Uniform convergence for any continuous observation of the law, such as
a bounded continuous field test or a metrizable coordinate profile. -/
theorem uniform_read {E : Type*} [UniformSpace E]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    (hB : IsCompact B) {J : FieldLaw 2 → E} (hJ : Continuous J) :
    TendstoUniformlyOn
      (fun j d => J (law ν S (probeUnit ν S p) (spacing (t j + d))))
      (fun d => J (timeAct p d μ)) atTop B := by
  apply on_window ht hY hB (F := fun r P => J (act p r P))
    (fun u d => J (law ν S (probeUnit ν S p) (spacing (u + d))))
    (hJ.comp_continuousOn (continuousOn_act_joint hν hS hp))
  intro k s d hk hs
  exact (hJ.tendsto _).comp (tendsto_timeAct hν hS hp (ht.comp hk) (hY.comp hk) hs)

theorem uniform_mixedMoment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    (hB : IsCompact B) {n : ℕ} (f : Fin n → SpinTest 2) :
    TendstoUniformlyOn
      (fun j d => mixedMoment (law ν S (probeUnit ν S p) (spacing (t j + d))) f)
      (fun d => mixedMoment (timeAct p d μ) f) atTop B := by
  apply on_window ht hY hB (F := fun r P => mixedMoment (act p r P) f)
    (fun u d => mixedMoment (law ν S (probeUnit ν S p) (spacing (u + d))) f)
    (continuousOn_mixedMoment_act hν hS hp f)
  intro k s d hk hs
  exact ((timeAct_limit hν hS hp (ht.comp hk) (hY.comp hk) hs).1.2 n f).2.2

theorem uniform_gain (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    (hB : IsCompact B) :
    TendstoUniformlyOn
      (fun j d => probeNorm ν S p (spacing (t j + d)) / probeNorm ν S p (spacing (t j)))
      (fun d => gain p (spacing d) μ) atTop B := by
  apply on_window ht hY hB (F := gain p)
    (fun u d => probeNorm ν S p (spacing (u + d)) / probeNorm ν S p (spacing u))
    (continuousOn_gain_joint hν hS hp)
  intro k s d hk hs
  exact (timeAct_limit hν hS hp (ht.comp hk) (hY.comp hk) hs).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
end
