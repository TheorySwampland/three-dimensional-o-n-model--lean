module

public import ONModel3D.StatisticalMechanics.Directional.Spread
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FieldSimp

/-! Compare the two normalized averages on the good set before restoring
its complement, ising-ii/random.md, lines 101–106. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory ProbabilityTheory

theorem restricted_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {G : Set X} (hG : MeasurableSet G)
    (hp : 0 < μ.real G) (hq : 0 < ν.real G) {r f : X → ℝ}
    (hr : Measurable r) (hf : Measurable f) (hpos : ∀ x ∈ G, 0 < r x)
    (hi : IntegrableOn r G ν) (hif : IntegrableOn (fun x => r x * f x) G ν)
    (hm : μ.real G = ∫ x in G, r x ∂ν)
    (hfm : (∫ x in G, f x ∂μ) = ∫ x in G, r x * f x ∂ν)
    {g c : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hs : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ g)
    (ht : ∀ x ∈ G, ∀ y ∈ G, r x ≤ Real.exp (4*c) * r y) :
    |(∫ x in G, f x ∂μ) / μ.real G - (∫ x in G, f x ∂ν) / ν.real G| ≤ Real.tanh c * g := by
  let K := ν.real G / μ.real G
  have hk : 0 < K := div_pos hq hp
  have hν : ν G ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).mp hq.ne'
  have : IsProbabilityMeasure (ProbabilityTheory.cond ν G) := cond_isProbabilityMeasure hν
  have hav (w : X → ℝ) :
      (∫ x, w x ∂ProbabilityTheory.cond ν G) = (∫ x in G, w x ∂ν) / ν.real G := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      div_eq_inv_mul, Measure.real]
  have hscale {w : X → ℝ} (hw : Integrable w (ν.restrict G)) :
      (∫ x, K * w x ∂ProbabilityTheory.cond ν G) = (∫ x in G, w x ∂ν) / μ.real G := by
    have he : (∫ x in G, K * w x ∂ν) = K * ∫ x in G, w x ∂ν := hw.integral_smul K
    rw [hav, he]
    unfold K
    field_simp
  have hn : (∫ x, K * r x ∂ProbabilityTheory.cond ν G) = 1 := by
    rw [hscale hi, ← hm, div_self hp.ne']
  have hp' : ∀ᵐ x ∂ProbabilityTheory.cond ν G, 0 < K * r x :=
    ae_cond_of_forall_mem hG fun x hx => mul_pos hk (hpos x hx)
  have h := spread_le (ProbabilityTheory.cond ν G) (r := fun x => K * r x)
    (measurable_const.mul hr) hf
    hp' hn hg hc (ae_cond_of_forall_mem hG fun x hx => ae_cond_of_forall_mem hG (hs x hx))
    (ae_cond_of_forall_mem hG fun x hx => ae_cond_of_forall_mem hG fun y hy => by
      rw [mul_left_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (ht x hx y hy) hk.le)
  simp only [mul_assoc K, hscale hif, hav f, ← hfm] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Directional
