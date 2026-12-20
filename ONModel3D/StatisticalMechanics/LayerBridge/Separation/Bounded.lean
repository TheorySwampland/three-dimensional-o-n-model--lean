module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.NormNum

/-! Bounded densities from continuous tests in os/vector/bridge.md,
lines 61–69. The order test applies to signed integrable functions.
For two laws, take their densities against their sum, then choose the
quotient in the prescribed interval everywhere. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private theorem approximate_indicator (m : Measure X) [IsFiniteMeasure m]
    {s : Set X} (hs : MeasurableSet s) :
    ∃ F : ℕ → C(X,ℝ), (∀ n x, F n x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ᵐ x ∂m, Tendsto (fun n => F n x) atTop (𝓝 (s.indicator (fun _ => (1:ℝ)) x)) := by
  let u := s.indicator (fun _ => (1:ℝ))
  have hi : MemLp u 1 m := (memLp_const (μ := m) (1:ℝ)).indicator hs.nullMeasurableSet
  have hd := ContinuousMap.toLp_denseRange ℝ m ℝ (p := 1) (by norm_num)
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hd (hi.toLp u))
  choose G hG using hv
  have hg : TendstoInMeasure m (fun n => ⇑(G n)) atTop u := by
    refine (tendstoInMeasure_of_tendsto_Lp ht).congr (fun n => ?_) hi.coeFn_toLp
    rw [← hG n]
    exact ContinuousMap.coeFn_toLp _ _
  obtain ⟨k, _, hk⟩ := hg.exists_seq_tendsto_ae
  refine ⟨fun n => ⟨fun x => max 0 (min (G (k n) x) 1),
    continuous_const.max ((G (k n)).continuous.min continuous_const)⟩, ?_, ?_⟩
  · exact fun _ _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  · filter_upwards [hk] with x hx
    have hu : u x ∈ Set.Icc (0:ℝ) 1 := by by_cases h : x ∈ s <;> simp [u,h]
    have he := (tendsto_const_nhds (x := (0:ℝ))).max (hx.min (tendsto_const_nhds (x := (1:ℝ))))
    rw [min_eq_left hu.2, max_eq_right hu.1] at he
    exact he

theorem ae_le_of_tests {m : Measure X} [IsFiniteMeasure m] {p q : X → ℝ}
    (hp : Integrable p m) (hq : Integrable q m)
    (h : ∀ F : C(X,ℝ), (∀ x, 0 ≤ F x) → (∫ x, F x * p x ∂m) ≤ ∫ x, F x * q x ∂m) :
    p ≤ᵐ[m] q := by
  apply ae_le_of_forall_setIntegral_le hp hq
  intro s hs _
  obtain ⟨F, hb, ht⟩ := approximate_indicator m hs
  have hl {u : X → ℝ} (hu : Integrable u m) :
      Tendsto (fun n => ∫ x, F n x * u x ∂m) atTop (𝓝 (∫ x in s, u x ∂m)) := by
    rw [← integral_indicator hs]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
      (fun n => (F n).continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      hu.norm (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hb n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n x).2
    · filter_upwards [ht] with x hx
      have he := hx.mul_const (u x)
      by_cases hxs : x ∈ s <;> simpa [hxs] using he
  exact le_of_tendsto_of_tendsto (hl hp) (hl hq)
    (Eventually.of_forall fun n => h (F n) fun x => (hb n x).1)

theorem exists_density_of_tests (m ν : Measure X) [IsProbabilityMeasure m]
    [IsProbabilityMeasure ν] {c C : ℝ} (hc : 0 < c)
    (h : ∀ F : C(X,ℝ), (∀ x, 0 ≤ F x) →
      c * (∫ x, F x ∂m) ≤ (∫ x, F x ∂ν) ∧ (∫ x, F x ∂ν) ≤ C * (∫ x, F x ∂m)) :
    ∃ q : X → ℝ, Measurable q ∧ (∀ x, q x ∈ Set.Icc c C) ∧
      ∀ F : C(X,ℝ), (∫ x, F x ∂ν) = ∫ x, F x * q x ∂m := by
  let ρ := m + ν
  let a (x : X) := (m.rnDeriv ρ x).toReal
  let b (x : X) := (ν.rnDeriv ρ x).toReal
  have hm : m ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hn : ν ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have ha : Integrable a ρ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top m _))
  have hb : Integrable b ρ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν _))
  have hw (t : ℝ) (F : C(X,ℝ)) :
      (∫ x, F x * (t * a x) ∂ρ) = t * ∫ x, F x ∂m := by
    rw [← integral_toReal_rnDeriv_mul hm (f := ⇑F), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [a]; ac_rfl)
  have hv (F : C(X,ℝ)) : (∫ x, F x * b x ∂ρ) = ∫ x, F x ∂ν := by
    simp_rw [mul_comm (F _)]
    exact integral_toReal_rnDeriv_mul hn
  have hlo := ae_le_of_tests (ha.const_mul c) hb (fun F hF => by
    rw [hw, hv]
    exact (h F hF).1)
  have hhi := ae_le_of_tests hb (ha.const_mul C) (fun F hF => by
    rw [hw, hv]
    exact (h F hF).2)
  have hcc : c ≤ C := by
    have h1 := h 1 (fun _ => zero_le_one)
    simpa using h1.1.trans h1.2
  let q (x : X) := max c (min (b x / a x) C)
  have hq : Measurable q := measurable_const.max
    (((Measure.measurable_rnDeriv ν ρ).ennreal_toReal.div
      (Measure.measurable_rnDeriv m ρ).ennreal_toReal).min measurable_const)
  refine ⟨q, hq, fun x => ⟨le_max_left _ _, max_le hcc (min_le_right _ _)⟩, fun F => ?_⟩
  rw [← integral_toReal_rnDeriv_mul hn (f := ⇑F),
    ← integral_toReal_rnDeriv_mul hm (f := fun x => F x * q x)]
  apply integral_congr_ae
  filter_upwards [hlo, hhi] with x hl hu
  change c * a x ≤ b x at hl
  change b x ≤ C * a x at hu
  change b x * F x = a x * (F x * q x)
  have he : b x = q x * a x := by
    rcases (show 0 ≤ a x from ENNReal.toReal_nonneg).eq_or_lt with hz | hp
    · have hb₀ : 0 ≤ b x := (mul_nonneg hc.le hz.le).trans hl
      rw [← hz, mul_zero] at hu ⊢
      exact le_antisymm hu hb₀
    · rw [show q x = b x / a x from (max_eq_right
        (le_min ((le_div_iff₀ hp).mpr hl) hcc)).trans (min_eq_left ((div_le_iff₀ hp).mpr hu)),
        div_mul_cancel₀ _ hp.ne']
  rw [he]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
