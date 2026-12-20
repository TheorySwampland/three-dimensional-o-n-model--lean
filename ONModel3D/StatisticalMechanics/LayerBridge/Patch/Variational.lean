module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Entropy
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Continuous tests for positive densities on a compact space,
os/vector/patch.md, line 56 and os/vector/bridge.md, lines 85–95. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (p q : C(X, ℝ))
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp1 : (∫ x, p x ∂ν) = 1) (hq1 : (∫ x, q x ∂ν) = 1)

include hp hq hp1

theorem entropy_test_le_one_way (H : C(X, ℝ)) :
    (∫ x, H x * p x ∂ν) - Real.log (∫ x, Real.exp (H x) * q x ∂ν) ≤
      ∫ x, (Real.log (p x) - Real.log (q x)) * p x ∂ν := by
  have hlp := p.continuous.log fun x => (hp x).ne'
  have hlq := q.continuous.log fun x => (hq x).ne'
  have h := Quenched.integral_sub_le_logTilt_sub ν (H.continuous.add hlq) hlp
  rw [integral_tilted] at h
  simp only [Length.logTilt, Pi.add_apply, Real.exp_add, Real.exp_log (hp _), Real.exp_log (hq _),
    hp1, div_one, smul_eq_mul, Real.log_one, sub_zero] at h
  have he (x : X) : p x * (H x + Real.log (q x) - Real.log (p x)) =
      H x * p x - (Real.log (p x) - Real.log (q x)) * p x := by ring
  simp only [he] at h
  rw [integral_sub (f := fun x => H x * p x)
    (g := fun x => (Real.log (p x) - Real.log (q x)) * p x)
    ((H.continuous.mul p.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hlp.sub hlq).mul p.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))] at h
  exact sub_le_comm.mp h

include hq1

theorem entropy_nonneg : 0 ≤ ∫ x, (Real.log (p x) - Real.log (q x)) * p x ∂ν := by
  simpa only [ContinuousMap.zero_apply, zero_mul, integral_zero, Real.exp_zero, one_mul,
    hq1, Real.log_one, sub_zero] using entropy_test_le_one_way ν p q hp hq hp1 0

theorem entropy_test_le (H : C(X, ℝ)) :
    (∫ x, H x * p x ∂ν) - Real.log (∫ x, Real.exp (H x) * q x ∂ν) ≤
      (∫ x, (Real.log (p x) - Real.log (q x)) * p x ∂ν) -
        (∫ x, (Real.log (p x) - Real.log (q x)) * q x ∂ν) := by
  refine (entropy_test_le_one_way ν p q hp hq hp1 H).trans ?_
  rw [sub_eq_add_neg]
  apply le_add_of_nonneg_right
  rw [← integral_neg]
  simpa only [← neg_mul, neg_sub] using entropy_nonneg ν q p hq hp hq1 hp1

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
