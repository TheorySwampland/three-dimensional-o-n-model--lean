module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Former
import Mathlib.Tactic.Linarith

/-! The duality of the stays and the law of the environment. A stay weighted with
the speed and the rate of arrival at its first site integrates to its last
environment, continuity/road.md (12). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set ProbabilityTheory
open Color
open Mark (Axes)
open Directional (adjacent)
open scoped ENNReal InnerProductSpace

variable {N : ℕ+} {β α : ℝ} {E : Axes N} {x y : Site} {B : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem measurable_speed (hβ : 0 ≤ β) (E : Axes N) (x : Site) : Measurable (speed β E x) :=
  (measurable_magnet' hβ (Local.axisP E) x).mul (measurable_magnet' hβ (Local.axisQ E) x)

theorem measurable_pressure (hβ : 0 ≤ β) (u : Spin N) (x : Site) :
    Measurable fun η : SpinConfiguration N => pressure β (amplitude u.val η) x :=
  (Finset.measurable_fun_sum _ fun y _ => measurable_height hβ 0 u y).const_mul β

theorem measurable_inflow (hβ : 0 ≤ β) (E : Axes N) (x : Site) : Measurable (inflow β E x) :=
  (measurable_height hβ 0 (Local.axisP E) x).mul (measurable_pressure hβ (Local.axisQ E) x)

theorem measurable_clock (α : ℝ) (E : Axes N) (B : Finset Site) : Measurable (clock α E B) :=
  Real.measurable_exp.comp (((measurable_allowance E B).const_mul α).neg)

theorem measurable_swirl_back (E : Axes N) (x : Site) : Measurable
    fun p : ℝ × SpinConfiguration N => swirlAt E x (-p.1) p.2 := by
  have h1 : Measurable fun p : ℝ × SpinConfiguration N => (-p.1, p.2) :=
    measurable_fst.neg.prodMk measurable_snd
  have h2 := (continuous_swirlAt E x).measurable.comp h1
  exact h2

/-- The weight of the environment before a stay of length θ which ends at η. -/
def prior (β α : ℝ) (E : Axes N) (B : Finset Site) (x : Site) (θ : ℝ)
    (η : SpinConfiguration N) : ℝ≥0∞ :=
  ENNReal.ofReal (clock α E B (swirlAt E x (-θ) η)) *
    ENNReal.ofReal (α * speed β E x (swirlAt E x (-θ) η) + inflow β E x (swirlAt E x (-θ) η)) *
      density β E x θ (swirlAt E x (-θ) η)

theorem measurable_prior (hβ : 0 ≤ β) (α : ℝ) (E : Axes N) (B : Finset Site) (x : Site) :
    Measurable fun p : ℝ × SpinConfiguration N => prior β α E B x p.1 p.2 := by
  have hs := measurable_swirl_back E x
  have h1 := (measurable_clock α E B).comp hs
  have h2 := (((measurable_speed hβ E x).const_mul α).add (measurable_inflow hβ E x)).comp hs
  have h3 : Measurable fun p : ℝ × SpinConfiguration N => (p.1, swirlAt E x (-p.1) p.2) :=
    measurable_fst.prodMk hs
  have h4 := (measurable_density hβ E x).comp h3
  exact (h1.ennreal_ofReal.mul h2.ennreal_ofReal).mul h4

theorem measurable_former (hβ : 0 ≤ β) (α : ℝ) (E : Axes N) (B : Finset Site) (x : Site) :
    Measurable fun p : ℝ × SpinConfiguration N =>
      (behind E x p.1).indicator (fun η => former β α E B x p.1 η) p.2 := by
  have hp : Measurable fun p : ℝ × SpinConfiguration N => amplitude E.p p.2 x :=
    (measurable_height_abs E.p x).comp measurable_snd
  have hq : Measurable fun p : ℝ × SpinConfiguration N => amplitude E.q p.2 x :=
    (measurable_height_abs E.q x).comp measurable_snd
  have hc : Measurable fun p : ℝ × SpinConfiguration N => Real.cos p.1 :=
    Real.measurable_cos.comp measurable_fst
  have hs : Measurable fun p : ℝ × SpinConfiguration N => Real.sin p.1 :=
    Real.measurable_sin.comp measurable_fst
  have h1 := measurable_tilt hβ (Local.axisP E) x (measurable_snd (α := ℝ)
    (β := SpinConfiguration N)) ((hp.mul hc).add (hq.mul hs))
  have h2 := measurable_tilt hβ (Local.axisQ E) x (measurable_snd (α := ℝ)
    (β := SpinConfiguration N)) ((hq.mul hc).sub (hp.mul hs))
  have hset : MeasurableSet {p : ℝ × SpinConfiguration N | p.2 ∈ behind E x p.1} :=
    (measurableSet_lt measurable_const hp).inter ((measurableSet_lt measurable_const hq).inter
      (measurableSet_lt measurable_const ((hq.mul hc).sub (hp.mul hs))))
  have h := ((measurable_prior hβ α E B x).mul (h1.mul h2).ennreal_ofReal).indicator hset
  exact h

theorem ae_shade_covered (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ covered E := by
  rw [shade, ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff (continuous_cover E).aemeasurable (isClosed_covered E).measurableSet).mpr
    (.of_forall fun σ => cover_mem E σ)

/-- The duality of one stay. -/
theorem lintegral_dual (hβ : 0 ≤ β) (hα : 0 ≤ α) (hg : IsGibbsState β ν)
    (hd : Disintegrates β 0 E ν) (hx : x ∈ B)
    (hl : ∀ᵐ η ∂(shade E ν).toMeasure, Lively β E x η) {G : SpinConfiguration N → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ η, ENNReal.ofReal (clock α E B η) *
        ENNReal.ofReal (α * speed β E x η + inflow β E x η) *
          ∫⁻ w, G w.2 ∂hold β E (x, η) ∂(shade E ν).toMeasure =
      ∫⁻ η, ENNReal.ofReal (clock α E B η * magnet β 0 (amplitude E.q η) x) * G η
        ∂(shade E ν).toMeasure := by
  let μ := (shade E ν).toMeasure
  let K (θ : ℝ) (η : SpinConfiguration N) : ℝ≥0∞ := prior β α E B x θ (swirlAt E x θ η) *
    G (swirlAt E x θ η)
  have hGs : Measurable fun w : State N => G w.2 := hG.comp measurable_snd
  have hfor : Measurable fun p : ℝ × SpinConfiguration N => swirlAt E x p.1 p.2 :=
    (continuous_swirlAt E x).measurable
  have hKm : Measurable fun p : ℝ × SpinConfiguration N => K p.1 p.2 := by
    have h1 : Measurable fun p : ℝ × SpinConfiguration N => (p.1, swirlAt E x p.1 p.2) :=
      measurable_fst.prodMk hfor
    have h2 := (measurable_prior hβ α E B x).comp h1
    exact h2.mul (hG.comp hfor)
  have hF := measurable_former hβ α E B x
  have h1 : ∀ᵐ η ∂μ, ENNReal.ofReal (clock α E B η) *
      ENNReal.ofReal (α * speed β E x η + inflow β E x η) * ∫⁻ w, G w.2 ∂hold β E (x, η) =
        ∫⁻ θ in Ioo 0 (Real.pi / 2), K θ η := by
    filter_upwards [ae_shade_covered E ν] with η hη
    rw [lintegral_hold hβ E _ hGs, ← lintegral_const_mul]
    · refine lintegral_congr fun θ => ?_
      simp only [K, prior, swirlAt_neg, cover_of_mem hη]
      ring
    · have h3 : Measurable fun θ : ℝ => ((θ, η) : ℝ × SpinConfiguration N) :=
        measurable_id.prodMk measurable_const
      have h4 := (measurable_density hβ E x).comp h3
      have h5 := (measurable_move E x).comp h3
      exact h4.mul (hG.comp h5)
  have h2 (θ : ℝ) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : ∫⁻ η, K θ η ∂μ =
      ∫⁻ η, (behind E x θ).indicator (fun η => former β α E B x θ η) η * G η ∂μ := by
    have hH : Measurable fun η => prior β α E B x θ η * G η := by
      have h3 : Measurable fun η : SpinConfiguration N => ((θ, η) : ℝ × SpinConfiguration N) :=
        measurable_const.prodMk measurable_id
      have h4 := (measurable_prior hβ α E B x).comp h3
      exact h4.mul hG
    have h3 := lintegral_ahead hβ hg hd x (sin_nonneg_of_quarter hθ) (cos_pos_of_quarter hθ) hH
    refine Eq.trans (lintegral_congr fun η => ?_) (h3.trans (lintegral_congr fun η => ?_))
    · by_cases ha : η ∈ ahead E x θ
      · rw [indicator_of_mem ha]
      · rw [indicator_of_notMem ha]
        simp only [K, prior, swirlAt_neg, density, indicator_of_notMem ha, mul_zero, zero_mul]
    · by_cases ha : η ∈ behind E x θ
      · rw [indicator_of_mem ha, indicator_of_mem ha, mul_right_comm]
        rfl
      · rw [indicator_of_notMem ha, indicator_of_notMem ha, zero_mul]
  calc _ = ∫⁻ η, (∫⁻ θ in Ioo 0 (Real.pi / 2), K θ η) ∂μ := lintegral_congr_ae h1
    _ = ∫⁻ θ in Ioo 0 (Real.pi / 2), ∫⁻ η, K θ η ∂μ := by
        refine lintegral_lintegral_swap (f := fun η θ => K θ η) ?_
        exact (hKm.comp measurable_swap).aemeasurable
    _ = ∫⁻ θ in Ioo 0 (Real.pi / 2), ∫⁻ η, (behind E x θ).indicator
          (fun η => former β α E B x θ η) η * G η ∂μ :=
        setLIntegral_congr_fun measurableSet_Ioo h2
    _ = ∫⁻ η, (∫⁻ θ in Ioo 0 (Real.pi / 2), (behind E x θ).indicator
          (fun η => former β α E B x θ η) η * G η) ∂μ :=
        lintegral_lintegral_swap (hF.mul (hG.comp measurable_snd)).aemeasurable
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_shade_covered E ν, hl] with η hη hlη
        have h3 : Measurable fun θ : ℝ => ((θ, η) : ℝ × SpinConfiguration N) :=
          measurable_id.prodMk measurable_const
        have h4 := hF.comp h3
        exact (lintegral_mul_const _ h4).trans
          (congrArg (· * G η) (lintegral_former hβ hα hη hx hlη))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
