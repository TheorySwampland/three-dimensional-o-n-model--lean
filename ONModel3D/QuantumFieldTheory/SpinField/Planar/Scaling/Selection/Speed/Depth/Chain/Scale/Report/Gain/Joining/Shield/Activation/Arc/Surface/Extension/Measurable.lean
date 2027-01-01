module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Slope

/-! The real coefficients are measurable from physical readings only on the sampled set. Iterated divided differences use one sequence inside that set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open MeasureTheory Network
open Translation (jet jet_series jet_le)
open Translation.Quadratic (zero_jet jet_slope)

variable {W : Type} [MeasurableSpace W] {B R : ℝ}
    {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}

variable {f : W → ℂ → ℂ}

theorem sample_sequence {p : ℝ → Prop}
    (hu : Tendsto u ℓ (𝓝[≠] 0)) (hp : ∀ᶠ i in ℓ, p (u i)) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧ ∀ n, v n ≠ 0 ∧ p (v n) := by
  have he : 0 ∈ closure {x | x ≠ 0 ∧ p x} :=
    mem_closure_of_tendsto (hu.mono_right nhdsWithin_le_nhds)
      ((hu.eventually (show ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 from self_mem_nhdsWithin)).and hp)
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp he
  exact ⟨v,ht,hv⟩

theorem measurable_sequence {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hf : ∀ w, AnalyticAt ℂ (f w) 0)
    (hm : ∀ n, v n ≠ 0 ∧ Measurable (fun w => (f w (v n)).re)) (j : ℕ) :
    Measurable fun w => jet (f w) j := by
  induction j generalizing f
  all_goals
    have ht : Tendsto (fun n => (v n : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto _).comp hv
    have h₀ : Measurable (fun w => (f w 0).re) :=
      measurable_of_tendsto_metrizable (f := fun n w => (f w (v n)).re)
        (fun n => (hm n).2) (tendsto_pi_nhds.mpr fun w =>
          (Complex.continuous_re.tendsto _).comp ((hf w).continuousAt.tendsto.comp ht))
  case zero => simp only [zero_jet]; exact h₀
  case succ j ih =>
    have he (n : ℕ) (w : W) : (dslope (f w) 0 (v n)).re =
        ((f w (v n)).re - (f w 0).re) / v n := by
      have h := congrArg Complex.re (sub_smul_dslope (f w) 0 (v n))
      rw [sub_zero,smul_eq_mul,Complex.re_ofReal_mul,Complex.sub_re] at h
      rw [eq_div_iff (hm n).1,mul_comm]
      exact h
    have hc := ih (f := fun w => dslope (f w) 0) (fun w => (hf w).dslope _)
      (fun n => ⟨(hm n).1,by
        simp only [he]
        exact ((hm n).2.sub h₀).div_const _⟩)
    rw [show (fun w => jet (f w) (j+1)) = (fun w => jet (dslope (f w) 0) j)
      from funext fun w => (jet_slope (hf w) j).symm]
    exact hc

theorem measurable_jet (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hf : ∀ w, AnalyticAt ℂ (f w) 0)
    (hm : ∀ᶠ i in ℓ, Measurable (fun w => (f w (u i)).re)) (j : ℕ) :
    Measurable fun w => jet (f w) j := by
  obtain ⟨v,hv,hp⟩ := sample_sequence (p := fun x => Measurable (fun w => (f w x).re)) hu hm
  exact measurable_sequence hv hf hp j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
