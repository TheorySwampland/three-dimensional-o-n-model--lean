module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Select
import Mathlib.Tactic.Positivity

/-! Measurable expectations against bounded magnetic records follow by clipped approximation. No joint measurability of the chosen field representatives is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Filter MeasureTheory
open scoped Topology Classical
variable {X : Type} [MeasurableSpace X]

open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (info)
open Zoom (views dense_clip cylinder_view)
variable {O : Set (Point 2)} {μ : FieldLaw 2}
    {ι : Type} [Countable ι] [Nonempty ι]

theorem clipped_limit {Y v : Field 2 → ℝ} (hY : MemLp Y 2 μ.toMeasure)
    (hv : MemLp v 2 μ.toMeasure) (g : ℕ → Sight O)
    (hh : ∀ k : ℕ, (∫ ω, (Y ω - (g k).val ω)^2 ∂μ.toMeasure) < (1/((k:ℝ)+1))^2) :
    Tendsto (fun k => ∫ ω, (g k).val ω * v ω ∂μ.toMeasure) atTop
      (𝓝 (∫ ω, Y ω * v ω ∂μ.toMeasure)) := by
  let a := Real.sqrt (∫ ω, (v ω)^2 ∂μ.toMeasure)
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const a
  rw [zero_mul] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_lt_const hε] with k hk
  have hg : MemLp (g k).val 2 μ.toMeasure :=
    MemLp.of_bound (g k).property.1.1.measurable.aestronglyMeasurable 1
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le ((g k).property.2 ω))
  rw [dist_comm,Real.dist_eq,← integral_sub (show Integrable (fun ω => Y ω * v ω) μ.toMeasure from hY.integrable_mul hv) (show Integrable (fun ω => (g k).val ω * v ω) μ.toMeasure from hg.integrable_mul hv)]
  simp only [← sub_mul]
  have h₁ := OrderedPhase.Wick.abs_integral_mul_le_sqrt
    (f := fun ω => Y ω - (g k).val ω) (g := v) (hY.sub hg).integrable_sq hv.integrable_sq
  have h₂ := Real.sqrt_le_sqrt (hh k).le
  rw [Real.sqrt_sq (by positivity)] at h₂
  exact (h₁.trans (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _))).trans_lt hk

theorem select_record (f : ℕ → X → Sight O → ℝ) (P : X → (Field 2 → ℝ) → Prop)
    (hm : ∀ n Y, Measurable fun x => f n x Y)
    (hb : ∀ x Y, ∃ C, ∀ n, |f n x Y| ≤ C)
    (h : ∀ x (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
      ∃ v, P x v ∧ ∀ Y, Tendsto (fun n => f n x Y) (U : Filter ℕ)
        (𝓝 (∫ ω, Y.val ω * v ω ∂μ.toMeasure)))
    (hv : ∀ x v, P x v → MemLp v 2 μ.toMeasure)
    (Y : ι → Field 2 → ℝ) (hY : ∀ i, Measurable[info O] (Y i))
    (hy : ∀ i ω, |Y i ω| ≤ 1) :
    ∃ v : X → Field 2 → ℝ, (∀ x, P x (v x)) ∧
      ∀ i, Measurable fun x => ∫ ω, Y i ω * v x ω ∂μ.toMeasure := by
  have h₀ (i) : MemLp (Y i) 2 μ.toMeasure := MemLp.of_bound
    ((hY i).mono (Recovery.Strong.Magnetic.info_le O) le_rfl).aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hy i ω))
  choose u hu hu' he using fun i (k : ℕ) =>
    dense_clip (hY i) (h₀ i) (hy i) (show 0 < (1/((k:ℝ)+1))^2 by positivity)
  let g : ι × ℕ → Sight O := fun p => ⟨u p.1 p.2,cylinder_view (hu p.1 p.2),hu' p.1 p.2⟩
  obtain ⟨v,hv',hh⟩ := select_views f P hm hb h g
  refine ⟨v,hv',fun i => measurable_of_tendsto_metrizable
    (fun k => hh (i,k)) (tendsto_pi_nhds.mpr fun x => ?_)⟩
  exact clipped_limit (h₀ i) (hv x _ (hv' x)) (fun k => g (i,k)) (he i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
