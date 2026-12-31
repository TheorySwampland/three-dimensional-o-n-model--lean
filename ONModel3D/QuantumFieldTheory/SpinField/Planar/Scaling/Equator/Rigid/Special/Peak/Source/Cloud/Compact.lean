module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Compact
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Small-volume sets cost uniformly little for the signed
magnetic packets. Removing a compact neighborhood of the
separated charts is therefore valid along the original filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {L D : ℝ} {s : Set X}

theorem small_set (hi : Integrable f μ) (hs : Integrable (fun x => (f x)^2) μ)
    (hL : (∫ x, (f x)^2 ∂μ) ≤ L) (hd : 0 < D) (s : Set X) :
    |∫ x in s, f x ∂μ| ≤ μ.real s * D + L / D := by
  have hm : ∀ x : X, |f x| ≤ D + (f x)^2 / D := by
    intro x
    rw [← sub_le_iff_le_add', le_div_iff₀ hd]
    nlinarith only [sq_nonneg (|f x| - D), sq_abs (f x), sq_nonneg D, sq_nonneg (f x)]
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.integrableOn.abs
    ((integrable_const D).add (hs.integrableOn.div_const D)) hm).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hs.integrableOn.div_const _), setIntegral_const,
    smul_eq_mul, integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    ((setIntegral_le_integral hs (.of_forall fun _ => sq_nonneg _)).trans hL) hd.le)

theorem small_volume (hL : 0 ≤ L) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {f : X → ℝ}, Integrable f μ → Integrable (fun x => (f x)^2) μ →
      (∫ x, (f x)^2 ∂μ) ≤ L → ∀ s, μ.real s < δ → |∫ x in s, f x ∂μ| < ε := by
  let D := (L + 1) / (ε/2)
  have hd : 0 < D := by unfold D; positivity
  have hl : L / D < ε/2 := by
    rw [div_lt_iff₀ hd]
    unfold D
    rw [mul_div_cancel₀ _ (half_pos he).ne']
    exact lt_add_one _
  refine ⟨ε/2 / D, by positivity, fun hi hs hm s hv => ?_⟩
  exact (small_set hi hs hm hd s).trans_lt
    ((add_lt_add ((lt_div_iff₀ hd).mp hv) hl).trans_eq (add_halves ε))

variable [MetricSpace X] [BorelSpace X] [Measure.InnerRegularCompactLTTop μ]
    {u : Ultrafilter ℕ} {F : ℕ → X → ℝ} {K : Set X}

theorem compact_remainder (hk : MeasurableSet K) (ha : ∀ᵐ x ∂μ, x ∈ K)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ s ⊆ K, IsCompact s ∧ μ.real sᶜ < δ := by
  obtain ⟨s, hs, hc, hh⟩ := hk.exists_isCompact_sdiff_lt (measure_ne_top μ K)
    (ENNReal.ofReal_pos.mpr hd).ne'
  have he : sᶜ =ᵐ[μ] K \ s := by
    filter_upwards [ha] with x hx
    simp [hx]
  refine ⟨s, hs, hc, ?_⟩
  rw [Measure.real, measure_congr he]
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top μ (K \ s)) ENNReal.ofReal_ne_top).mpr hh).trans_eq
    (ENNReal.toReal_ofReal hd.le)

def Second (μ : Measure X) (L : ℝ) (f : X → ℝ) : Prop :=
  Integrable (fun x => (f x)^2) μ ∧ Integrable f μ ∧ (∫ x, (f x)^2 ∂μ) ≤ L

theorem converge (hu : (u : Filter ℕ) ≤ atTop) (hk : MeasurableSet K)
    (ha : ∀ᵐ x ∂μ, x ∈ K) (h : Lattice.Varying u K F f)
    (hF : ∀ᶠ i in u, Second μ L (F i)) (hf : Second μ L f) :
    Tendsto (fun i => ∫ x, F i x ∂μ) u (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨hi, hj, hl⟩ := hf
  have hL := (integral_nonneg fun x => sq_nonneg (f x)).trans hl
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/3 := by positivity
  obtain ⟨δ, hd, hδ⟩ := small_volume (μ := μ) hL he'
  obtain ⟨s, hs, hc, hm⟩ := compact_remainder hk ha hd
  have hv : Lattice.Varying u s F f := fun x hx y hy =>
    h x (hs hx) y (hy.mono_right (nhdsWithin_mono x hs))
  have ht := hv.integral (μ := μ) hu hc
    (hF.mono fun _ hi => hi.2.1.integrableOn.aestronglyMeasurable)
  have h₀ := hδ hj hi hl _ hm
  filter_upwards [hF, Metric.tendsto_nhds.mp ht _ he'] with i hi hi'
  have h₁ := hδ hi.2.1 hi.1 hi.2.2 _ hm
  rw [setIntegral_compl hc.measurableSet hj, ← Real.dist_eq, dist_comm] at h₀
  rw [setIntegral_compl hc.measurableSet hi.2.1, ← Real.dist_eq] at h₁
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add h₁
    ((dist_triangle _ _ _).trans_lt (add_lt_add hi' h₀)))).trans_eq (by ring)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
