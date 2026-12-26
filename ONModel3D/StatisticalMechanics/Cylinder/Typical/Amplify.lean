module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Signs
import Mathlib.Tactic

/-! Testing many translates against a common tilt. The overlap estimate prevents the entropy cost from being paid for each translate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram.Length (logTilt)
open PhaseDiagram.Quenched (integral_tilted_le_logTilt_add_two_mul)

namespace Sample

variable {T X : Type} [AddCommGroup T] [Fintype T] [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [CompactSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {D : T → X → ℝ} {c t v m : ℝ} {n : ℕ} {w : T → ℝ}

theorem amplify (hD : ∀ i, Continuous (D i)) (hc : 0 ≤ c)
    (h : ∀ g, (∫ σ, Real.exp (test D g σ) ∂μ) ≤ Real.exp (c * ∑ i, g i ^ 2))
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hv : ∑ i, w i ^ 2 ≤ v)
    (hm : ∀ a, (∫ σ, |test D (slide w a) σ| ∂ν) = m)
    (ht : 0 ≤ t) (n : ℕ) :
    ∃ (G : X → ℝ) (f : T → ℝ), Continuous G ∧ Bound μ D c n f G ∧
      (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = n*t ∧
      (∑ i, f i ^ 2) ≤ n*t^2*(v + n/Fintype.card T) ∧
      (∫ σ, G σ ∂ν) = n*t*m := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, continuous_const, ?_, fun _ => le_rfl, by simp,
      by simp, by simp⟩
    intro g
    simpa only [zero_add, Nat.cast_zero, sq_abs] using h g
  | succ n ih =>
    obtain ⟨G,f,hG,hb,hf,hf1,hf2,hgm⟩ := ih
    obtain ⟨a,ha⟩ := next_cost ht hs hv hf1 hf2
    have ht' : Continuous fun σ => t * |test D (slide w a) σ| :=
      (continuous_test hD _).abs.const_mul t
    refine ⟨fun σ => G σ + t * |test D (slide w a) σ|,
      fun i => f i + t * slide w a i, hG.add ht',
      absolute hb hc hf (fun i => hw (i-a)) ht hD hG, fun i => add_nonneg (hf i)
        (mul_nonneg ht (hw _)), ?_, ha, ?_⟩
    · rw [sum_add_distrib, ← mul_sum, sum_slide, hs, hf1, Nat.cast_succ]
      ring
    · rw [integral_add (hG.integrable_of_hasCompactSupport (.of_compactSpace _))
        (ht'.integrable_of_hasCompactSupport (.of_compactSpace _)), hgm, integral_const_mul, hm,
        Nat.cast_succ]
      ring

theorem estimate {V : X → ℝ} {u : ℝ} (hV : Continuous V) (hn : 0 < n)
    (hB : ∀ x, |V x| ≤ n) (hD : ∀ i, Continuous (D i)) (hc : 0 ≤ c)
    (h : ∀ g, (∫ σ, Real.exp (test D g σ) ∂μ) ≤ Real.exp (c * ∑ i, g i ^ 2))
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hv : ∑ i, w i ^ 2 ≤ v)
    (hm : ∀ a, (∫ σ, |test D (slide w a) σ| ∂μ.tilted V) = m)
    (hu : 0 < u) (hcost : v + n/Fintype.card T ≤ u ^ 2) :
    m ≤ (3 + c) * u := by
  have : IsProbabilityMeasure (μ.tilted V) :=
    isProbabilityMeasure_tilted (hV.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨G,f,hG,hb,-,-,hf,hgm⟩ := amplify hD hc h hw hs hv hm (inv_pos.mpr hu).le n
  have hq : ∑ i, f i ^ 2 ≤ n := by
    refine (hf.trans (mul_le_mul_of_nonneg_left hcost (by positivity))).trans_eq ?_
    field_simp
  have hg : logTilt μ G ≤ n + c * n := by
    have hi := hG.rexp.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
    apply (Real.log_le_iff_le_exp (integral_exp_pos hi)).mpr
    have hz := hb (fun _ => 0)
    simp only [test, zero_mul, sum_const_zero, add_zero, abs_zero] at hz
    exact hz.trans (Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq hc)))
  have he := integral_tilted_le_logTilt_add_two_mul μ hV hG hB
  rw [hgm] at he
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (mul_pos hn' (inv_pos.mpr hu))
  rw [show n * u⁻¹ * ((3 + c) * u) = 3*n + c*n by field_simp]
  linarith

end Sample


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
