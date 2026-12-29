module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Variation

/-! The real peak giving half of the speed envelope has the same
magnetic limit as the visited mesh point, even for unbounded time
separations. All limits use the same probe unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {b : ℝ → ℝ} {s₀ ℓ t₀ β η B : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hβ' : β < 1) (hη : 0 < η)
    (hb : ∀ t ≥ t₀, 0 ≤ b t) (hB : ∀ t ≥ t₀, b t ≤ B)
    (hH : Envelope (exponential b t₀ η) ℓ)
    (hv : ∀ i, Bound (exponential b t₀ η) β (measurement ν S p i ∘ spacing))

include hν hS hp hℓ hβ hβ' hη hb hB hH hv

theorem witness {n : ℕ → ℕ} {s : ℕ → ℝ}
    (hn : Tendsto n atTop (visit ν S p Q s₀ ℓ))
    (hs : Tendsto s atTop atTop)
    (ha : ∀ i, error β (time s₀ ℓ (n i)) ≤ exponential b t₀ η (time s₀ ℓ (n i)))
    (hpeak : ∀ i, exponential b t₀ η (time s₀ ℓ (n i)) ≤
      2 * Real.exp (-η * |s i - time s₀ ℓ (n i)|) * b (s i)) :
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (spacing (s i))) Q := by
  obtain ⟨hn',hQ⟩ := (tendsto_probe_visit_iff hν hS hp (vanishing_mesh _ hℓ)).mp hn
  have ht := (tendsto_time s₀ hℓ).comp hn'
  have ha' : Vanishing (spacing ∘ s) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hs
  have hcl : Q ∈ clusterLaws ν S p :=
    ⟨mesh s₀ ℓ ∘ n,(vanishing_mesh s₀ hℓ).comp hn',hQ.1⟩
  have hz : Tendsto (b ∘ s) atTop (𝓝 0) := by
    refine squeeze_zero' ((hs.eventually_ge_atTop t₀).mono fun _ hi => hb _ hi) ?_
      ((vanishing hH hℓ).comp hs)
    filter_upwards [hs.eventually_ge_atTop t₀] with i hi
    simpa only [sub_self,abs_zero,mul_zero,Real.exp_zero,one_mul,Function.comp_apply] using
      le_exponential hη.le hb hB (s i) hi
  have readings (a : Separate.Test) :
      Tendsto (fun i => measurement ν S p a (spacing (s i))) atTop (𝓝 (Separate.read a Q)) := by
    obtain ⟨D,_,L,hg⟩ := variation hη hb hB hβ hβ' (hv a)
    have hm := hz.const_mul D
    rw [mul_zero] at hm
    have diff : Tendsto (fun i => measurement ν S p a (spacing (s i)) -
        measurement ν S p a (mesh s₀ ℓ (n i))) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hm
      filter_upwards [ht.eventually_ge_atTop L,hs.eventually_ge_atTop L] with i hi hi'
      exact hg _ hi _ hi' (ha i) (hpeak i)
    have hu : Tendsto (fun i => measurement ν S p a (mesh s₀ ℓ (n i))) atTop
        (𝓝 (Separate.read a Q)) := Separate.sync hQ a
    simpa only [sub_add_cancel,zero_add] using diff.add hu
  apply probe_limit_of_tendsto hν hS hp ha'
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨k,P,hk,hP,_⟩ := probe_extract hν hS hp (ha'.comp hu)
  have hv' := hu.comp hk.tendsto_atTop
  have hcl' : P ∈ clusterLaws ν S p := ⟨_,ha'.comp hv',hP.1⟩
  have he := Separate.eq hν hS hp hcl' hcl fun i =>
    tendsto_nhds_unique (Separate.sync hP i) ((readings i).comp hv')
  exact ⟨k,he ▸ hP.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
