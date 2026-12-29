module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Fixed.Fiber

/-! On any subsequence with almost sure agreement of the letters and
convergence of the observed values, the predictions converge in mean. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Fixed

open MeasureTheory Filter
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {u : Ξ → I} {Y : Ξ → ℝ}
    {r : ℕ → Ξ → I} {V : ℕ → Ξ → ℝ} {c : ℕ → I → ℝ}

theorem along (hr : ∀ n, Measurable (r n)) (hu : Measurable u)
    (he : ∀ᵐ x ∂ρ, ∀ᶠ n in atTop, r n x = u x)
    (hv : ∀ n, Measurable (V n)) (hV : ∀ n x, V n x ∈ Set.Icc (0:ℝ) 1)
    (hy : Integrable Y ρ)
    (ht : ∀ᵐ x ∂ρ, Tendsto (fun n => V n x) atTop (𝓝 (Y x)))
    (hc : ∀ n i, c n i = (∫ x in {x | r n x = i}, V n x ∂ρ) / ρ.real {x | r n x = i})
    (hC : ∀ n i, c n i ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ x, |c n (r n x) - (ρ[Y | MeasurableSpace.comap u inferInstance]) x|
      ∂ρ) atTop (𝓝 0) := by
  let P := ρ[Y | MeasurableSpace.comap u inferInstance]
  have hp : Measurable P := stronglyMeasurable_condExp.measurable.mono hu.comap_le le_rfl
  have hs : ∀ᵐ x ∂ρ, Tendsto (fun n => c n (r n x)) atTop (𝓝 (P x)) := by
    filter_upwards [positive ρ u,he] with x hx hx'
    have hl := (fiber hr hu he hv hV ht (u x)).div (mass hr hu he (u x)) hx
    rw [value hu hy x hx] at hl
    refine hl.congr' ?_
    filter_upwards [hx'] with n hn
    rw [hn,hc,Pi.div_apply]
  let E n x := |c n (r n x) - P x|
  have hm (n) : Measurable (E n) := by
    simpa only [E,Function.comp_def,Pi.sub_apply,Real.norm_eq_abs] using
      (((measurable_of_finite (c n)).comp (hr n)).sub hp).norm
  have hb (n) : ∀ᵐ x ∂ρ, ‖E n x‖ ≤ 1 := by
    filter_upwards [hs] with x hx
    have h : P x ∈ Set.Icc (0:ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hx (.of_forall fun k => hC k _)
    unfold E
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ h.1).trans (hC n _).2,(sub_le_self _ (hC n _).1).trans h.2⟩
  have hl : ∀ᵐ x ∂ρ, Tendsto (fun n => E n x) atTop (𝓝 0) := by
    filter_upwards [hs] with x hx
    simpa only [E,sub_self,abs_zero] using (hx.sub_const (P x)).abs
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := E) (f := fun _ => 0) (fun _ => 1) (fun n => (hm n).aestronglyMeasurable)
      (integrable_const _) hb hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Fixed
