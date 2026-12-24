module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Telescope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The increments of a monotone function under a shift of one parameter, summed
over all parameters of one width and averaged over a threshold, cost only the
total variation, if raising all these parameters is lowering the threshold,
continuity/scalar-variance/mass.md, after (12). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ} {σ t h : ℝ} {A : Finset ι}
  {Φ : ℝ → (ι → ℝ) → ℝ} {m ω z₀ z₁ : ℝ}


omit [Fintype ι] [DecidableEq ι] in
theorem intervalIntegrable_of_bounded {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ z, |g z| ≤ B) (a b : ℝ) : IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := B)).mono_fun hg.aestronglyMeasurable
    (ae_of_all _ fun z => (hB z).trans (le_abs_self B))

omit [Fintype ι] [DecidableEq ι] in
theorem abs_le_of_range {y : ℝ} (h0 : m ≤ y) (h1 : y ≤ m + ω) : |y| ≤ |m| + |m + ω| :=
  abs_le.mpr ⟨by linarith only [h0, neg_abs_le m, abs_nonneg (m + ω)],
    by linarith only [h1, le_abs_self (m + ω), abs_nonneg m]⟩

omit [DecidableEq ι] in
theorem abs_mean_le (hs : ∀ a, 0 < s a) {g : (ι → ℝ) → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ ξ, |g ξ| ≤ B) : |∫ ξ, g ξ ∂noise s| ≤ B := by
  have := isProbabilityMeasure_noise hs
  refine abs_integral_le_integral_abs.trans ((integral_mono (integrable_of_bounded hg hB).abs
    (integrable_const _) hB).trans_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

omit [DecidableEq ι] in
theorem measurable_mean (hs : ∀ a, 0 < s a) (hm : Measurable fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) :
    Measurable fun z => ∫ ξ, Φ z ξ ∂noise s :=
  have := isProbabilityMeasure_noise hs
  (hm.stronglyMeasurable.integral_prod_right' (ν := noise s)).measurable

omit [DecidableEq ι] in
theorem intervalIntegrable_increment (hs : ∀ a, 0 < s a)
    (hm : Measurable fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) {B : ℝ} (hB : ∀ z ξ, |Φ z ξ| ≤ B)
    (v w : ι → ℝ) (a b : ℝ) : IntervalIntegrable
      (fun z => ∫ ξ, (Φ z (ξ + v) - Φ z (ξ + w)) ∂noise s) volume a b := by
  have hm' : Measurable fun p : ℝ × (ι → ℝ) => Φ p.1 (p.2 + v) - Φ p.1 (p.2 + w) :=
    (hm.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub
      (hm.comp (measurable_fst.prodMk (measurable_snd.add_const _)))
  exact intervalIntegrable_of_bounded
    (measurable_mean (Φ := fun z ξ => Φ z (ξ + v) - Φ z (ξ + w)) hs hm')
    (fun z => abs_mean_le hs (hm'.comp (measurable_const.prodMk measurable_id))
      fun ξ => (abs_sub _ _).trans (add_le_add (hB _ _) (hB _ _))) a b

omit [Fintype ι] [DecidableEq ι] in
/-- The mean increment of a bounded function under a shift of the threshold. -/
theorem integral_lower_le {F : ℝ → ℝ} (hF : Measurable F) (hF0 : ∀ z, m ≤ F z)
    (hF1 : ∀ z, F z ≤ m + ω) (ht : 0 ≤ t) (z₀ z₁ : ℝ) :
    ∫ z in z₀..z₁, (F (z - t) - F z) ≤ t * ω := by
  have hb (z : ℝ) : |F z| ≤ |m| + |m + ω| := abs_le_of_range (hF0 z) (hF1 z)
  have hi (a b : ℝ) : IntervalIntegrable F volume a b :=
    intervalIntegrable_of_bounded hF hb a b
  have h1 : IntervalIntegrable (fun z => F (z - t)) volume z₀ z₁ :=
    intervalIntegrable_of_bounded (hF.comp (measurable_id.sub_const t)) (fun _ => hb _) _ _
  rw [intervalIntegral.integral_sub h1 (hi _ _), intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)]
  have h2 : ∫ z in (z₀ - t)..z₀, F z ≤ t * (m + ω) := by
    refine (intervalIntegral.integral_mono_on (by linarith only [ht]) (hi _ _)
      intervalIntegrable_const fun z _ => hF1 z).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3 : t * m ≤ ∫ z in (z₁ - t)..z₁, F z := by
    refine le_of_eq_of_le ?_ (intervalIntegral.integral_mono_on (by linarith only [ht])
      intervalIntegrable_const (hi _ _) fun z _ => hF0 z)
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith only [h2, h3]

variable (hs : ∀ a, 0 < s a) (hA : ∀ a ∈ A, s a = σ)
  (hm : Measurable fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) (hmono : ∀ z, Monotone (Φ z))
  (h0 : ∀ z ξ, m ≤ Φ z ξ) (h1 : ∀ z ξ, Φ z ξ ≤ m + ω)
  (hraise : ∀ z t ξ, 0 ≤ t → Φ z (ξ + raise A t) ≤ Φ (z - t) ξ) (hz : z₀ ≤ z₁) (hh : 0 ≤ h)
include hs hA hm hmono h0 h1 hraise hz hh

/-- The shifts of the parameters in `A` cost only the total variation. -/
theorem sum_shift_le : ∑ a ∈ A, ∫ z in z₀..z₁, ∫ ξ, (Φ z (ξ + Pi.single a h) - Φ z ξ) ∂noise s ≤
    h * Real.exp (h / σ) * ω := by
  have := isProbabilityMeasure_noise hs
  have hb (z : ℝ) (ξ : ι → ℝ) : |Φ z ξ| ≤ |m| + |m + ω| := abs_le_of_range (h0 z ξ) (h1 z ξ)
  have hmz (z : ℝ) : Measurable (Φ z) := hm.comp (measurable_const.prodMk measurable_id)
  let F (z : ℝ) : ℝ := ∫ ξ, Φ z ξ ∂noise s
  have hF : Measurable F := measurable_mean hs hm
  have hiz (z : ℝ) : Integrable (Φ z) (noise s) := integrable_of_bounded (hmz z) (hb z)
  have hF0 (z : ℝ) : m ≤ F z := by
    have := integral_mono (integrable_const m) (hiz z) (h0 z)
    rwa [integral_const, probReal_univ, one_smul] at this
  have hF1 (z : ℝ) : F z ≤ m + ω := by
    have := integral_mono (hiz z) (integrable_const (m + ω)) (h1 z)
    rwa [integral_const, probReal_univ, one_smul] at this
  have hFb (z : ℝ) : |F z| ≤ |m| + |m + ω| := abs_mean_le hs (hmz z) (hb z)
  have hstep (k : ℕ) (hk : 0 < k) : ∑ a ∈ A, ∫ z in z₀..z₁,
      ∫ ξ, (Φ z (ξ + Pi.single a h) - Φ z ξ) ∂noise s ≤
        h * Real.exp (h / σ) * ω * Real.exp (A.card * (h / σ) / k) := by
    have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
    let t := h / k
    have ht : 0 ≤ t := div_nonneg hh hk'.le
    have hkt : k * t = h := mul_div_cancel₀ h hk'.ne'
    let c := k * Real.exp (h / σ) * Real.exp (A.card * (t / σ))
    have hc : 0 ≤ c := by positivity
    have hG (z : ℝ) : ∑ a ∈ A, ∫ ξ, (Φ z (ξ + Pi.single a h) - Φ z ξ) ∂noise s ≤
        c * (F (z - t) - F z) := by
      have e1 : ∑ a ∈ A, ∫ ξ, (Φ z (ξ + Pi.single a h) - Φ z ξ) ∂noise s ≤
          k * Real.exp (h / σ) * ∑ a ∈ A, ∫ ξ, (Φ z (ξ + Pi.single a t) - Φ z ξ) ∂noise s := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        have := single_steps_le hs (hmz z) (hmono z) (hb z) a ht k
        rwa [hkt, hA a ha] at this
      have e2 := sum_single_le hs (hmz z) (hmono z) (hb z) hA ht
      have e3 : ∫ ξ, (Φ z (ξ + raise A t) - Φ z ξ) ∂noise s ≤ F (z - t) - F z := by
        rw [integral_sub (integrable_shift hs (hmz z) (hb z) _) (hiz z)]
        exact sub_le_sub_right (integral_mono (integrable_shift hs (hmz z) (hb z) _) (hiz _)
          fun ξ => hraise z t ξ ht) _
      refine e1.trans ((mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul_of_nonneg_left e3
        (Real.exp_nonneg _))) (by positivity)).trans_eq ?_)
      simp only [c]
      ring
    have hi (a : ι) : IntervalIntegrable
        (fun z => ∫ ξ, (Φ z (ξ + Pi.single a h) - Φ z ξ) ∂noise s) volume z₀ z₁ := by
      simpa only [add_zero] using intervalIntegrable_increment hs hm hb (Pi.single a h) 0 z₀ z₁
    have hj : IntervalIntegrable (fun z => c * (F (z - t) - F z)) volume z₀ z₁ :=
      (intervalIntegrable_of_bounded ((hF.comp (measurable_id.sub_const t)).sub hF)
        (fun z => (abs_sub _ _).trans (add_le_add (hFb _) (hFb _))) z₀ z₁).const_mul c
    rw [← intervalIntegral.integral_finsetSum fun a _ => hi a]
    refine (intervalIntegral.integral_mono_on hz ((IntervalIntegrable.sum A
      fun a _ => hi a).congr fun z _ => Finset.sum_apply z A _) hj
        fun z _ => hG z).trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_lower_le hF hF0 hF1 ht z₀ z₁) hc).trans_eq ?_
    have e : A.card * (t / σ) = A.card * (h / σ) / k := by simp only [t]; ring
    simp only [c]
    rw [e, ← hkt]
    ring
  have hl : Tendsto (fun k : ℕ => h * Real.exp (h / σ) * ω * Real.exp (A.card * (h / σ) / k))
      atTop (𝓝 (h * Real.exp (h / σ) * ω)) := by
    have := (Real.continuous_exp.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat (A.card * (h / σ)))
    simpa using this.const_mul (h * Real.exp (h / σ) * ω)
  exact ge_of_tendsto hl (eventually_atTop.mpr ⟨1, fun k hk => hstep k hk⟩)

/-- The two-sided form of the bound. -/
theorem sum_shift_two_le : ∑ a ∈ A, ∫ z in z₀..z₁,
    ∫ ξ, (Φ z (ξ + Pi.single a h) - Φ z (ξ - Pi.single a h)) ∂noise s ≤
      2 * h * Real.exp (3 * h / σ) * ω := by
  have := isProbabilityMeasure_noise hs
  have hb (z : ℝ) (ξ : ι → ℝ) : |Φ z ξ| ≤ |m| + |m + ω| := abs_le_of_range (h0 z ξ) (h1 z ξ)
  have hmz (z : ℝ) : Measurable (Φ z) := hm.comp (measurable_const.prodMk measurable_id)
  have h2h : 0 ≤ 2 * h := by linarith only [hh]
  have hsum := sum_shift_le hs hA hm hmono h0 h1 hraise hz h2h
  have hle : ∀ a ∈ A, ∫ z in z₀..z₁,
      ∫ ξ, (Φ z (ξ + Pi.single a h) - Φ z (ξ - Pi.single a h)) ∂noise s ≤
        Real.exp (h / σ) * ∫ z in z₀..z₁, ∫ ξ, (Φ z (ξ + Pi.single a (2 * h)) - Φ z ξ) ∂noise s := by
    intro a ha
    rw [← intervalIntegral.integral_const_mul]
    have i1 := intervalIntegrable_increment hs hm hb (Pi.single a h) (-Pi.single a h) z₀ z₁
    have i2 := (intervalIntegrable_increment hs hm hb (Pi.single a (2 * h)) 0 z₀ z₁).const_mul (Real.exp (h / σ))
    simp only [← sub_eq_add_neg, add_zero] at i1 i2
    refine intervalIntegral.integral_mono_on hz i1 i2 fun z _ => ?_
    have := increment_shift_le hs (hmz z) (hmono z) (hb z) (single_nonneg a h2h) (-Pi.single a h)
    have e : ∑ b, |(-Pi.single a h : ι → ℝ) b| / s b = h / σ := by
      simp only [Pi.neg_apply, abs_neg]
      rw [cost_single, abs_of_nonneg hh, hA a ha]
    rw [e] at this
    refine le_of_eq_of_le ?_ this
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have e2 : ξ + -Pi.single a h + Pi.single a (2 * h) = ξ + Pi.single a h := by
      rw [two_mul, Pi.single_add]
      abel
    simp only [e2, sub_eq_add_neg]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)).trans_eq ?_
  rw [show 3 * h / σ = h / σ + 2 * h / σ by ring, Real.exp_add]
  ring


end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
