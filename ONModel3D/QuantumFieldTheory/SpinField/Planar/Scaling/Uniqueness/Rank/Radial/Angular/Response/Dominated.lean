module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Schwarz

/-! # Square-integrable convergence with an eventual common bound -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open MeasureTheory Filter
open scoped Topology

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f H : X → ℝ}

theorem dominated {F : ℕ → X → ℝ} (hF : ∀ᶠ i in atTop, Measurable (F i))
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (hH : MemLp H 2 μ) (hb : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, |F i x| ≤ H x) :
    MemLp f 2 μ ∧ (∀ᶠ i in atTop, MemLp (F i) 2 μ) ∧
      Tendsto (fun i => cost μ (fun x => F i x - f x)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hF.and hb)
  have hall : ∀ᵐ x ∂μ, ∀ i, |F (i + N) x| ≤ H x :=
    ae_all_iff.mpr fun i => (hN _ (Nat.le_add_left N i)).2
  have ht : ∀ᵐ x ∂μ, Tendsto (fun i => F (i + N) x) atTop (𝓝 (f x)) :=
    h.mono fun _ hx => hx.comp (tendsto_add_atTop_nat N)
  have hf : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (hN _ (Nat.le_add_left N i)).1.aestronglyMeasurable) ht
  have hl : ∀ᵐ x ∂μ, |f x| ≤ H x := by
    filter_upwards [ht, hall] with x hx hy
    exact le_of_tendsto hx.abs (Eventually.of_forall hy)
  refine ⟨hH.mono' hf (by simpa only [Real.norm_eq_abs] using hl), ?_, ?_⟩
  · filter_upwards [hF, hb] with i hi hj
    exact hH.mono' hi.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hj)
  have hd : Integrable (fun x => (H x + H x)^2) μ := (hH.add hH).integrable_sq
  rw [← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hd ?_
  · exact hF.mono fun _ hi => (hi.aestronglyMeasurable.sub hf).pow 2
  · filter_upwards [hb] with i hi
    filter_upwards [hi, hl] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hx hy)) _
  filter_upwards [h] with x hx
  simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using (hx.sub_const (f x)).pow 2

theorem dominated_curry {F : ℕ × ℕ → X → ℝ} {p : Filter ℕ} (hp : p ≤ atTop)
    (hm : ∀ᶠ j in atTop, ∀ᶠ i in atTop, Measurable (F (j,i)))
    (h : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, Tendsto (fun i => F (j,i) x) atTop (𝓝 (f x)))
    (hH : MemLp H 2 μ)
    (hb : ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ᵐ x ∂μ, |F (j,i) x| ≤ H x) :
    MemLp f 2 μ ∧ (∀ᶠ k in atTop.curry p, MemLp (F k) 2 μ) ∧
      Tendsto (fun k => cost μ (fun x => F k x - f x)) (atTop.curry p) (𝓝 0) := by
  have he := ((hm.and h).and hb).mono fun j hj =>
    dominated (F := fun i => F (j,i)) hj.1.1 hj.1.2 hH hj.2
  refine ⟨he.exists.choose_spec.1, eventually_curry_iff.mpr ?_, ?_⟩
  · exact he.mono fun _ hj => hj.2.1.filter_mono hp
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  exact he.mono fun _ hj => (Metric.tendsto_nhds.mp hj.2.2 ε hε).filter_mono hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
end
