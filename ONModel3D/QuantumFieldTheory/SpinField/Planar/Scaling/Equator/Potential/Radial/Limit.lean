module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Variation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Local L¹ control of the two comparisons at fixed arm and in the
limit of short arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {P : FieldLaw 2} {δ : FieldLaw 2 → ℝ} {t : ℕ → ℝ}

namespace Secant

variable (H : Secant ν S p δ)

def row (t : ℕ → ℝ) (n i : ℕ) (s : ℝ) := H.lattice n (spacing (t i + s))

def limitRow (P : FieldLaw 2) (n : ℕ) (s : ℝ) := H.field n (Orbit.timeAct p s P)

theorem limit_integrable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p) (n a : ℕ) :
    IntegrableOn (H.limitRow P n) (band a) :=
  ((H.continuous_field hν hS hp n).comp_continuous (Orbit.continuous_timeAct hν hS hp hP)
    (Orbit.timeAct_mem hν hS hp hP)).continuousOn.integrableOn_compact isCompact_Icc

theorem orbit_integrable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : H.Budget) (hP : P ∈ clusterLaws ν S p) (a : ℕ) :
    IntegrableOn (fun s => δ (Orbit.timeAct p s P)) (band a) := by
  have hi := (H.interval hν hS hp h hP (-(a : ℝ)) a).const_mul Real.pi⁻¹
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le
    ((neg_nonpos.mpr (Nat.cast_nonneg a)).trans (Nat.cast_nonneg a))).mp
  simpa only [speed, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] using hi

/-- Almost-everywhere finiteness suffices for local L¹ convergence.
The first secant dominates every remaining error. -/
theorem limit_mass (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : H.Budget) (hP : P ∈ clusterLaws ν S p) (a : ℕ) :
    Tendsto (fun n => mass a (fun s => δ (Orbit.timeAct p s P) - H.limitRow P n s))
      atTop (𝓝 0) := by
  let f s := δ (Orbit.timeAct p s P)
  let q n s := |f s - H.limitRow P n s|
  have hi (n : ℕ) : IntegrableOn (q n) (band a) :=
    ((H.orbit_integrable hν hS hp h hP a).sub (H.limit_integrable hν hS hp hP n a)).abs
  have hv := H.ae_value hν hS hp h hP (-(a : ℝ)) a
  rw [uIcc_of_le ((neg_nonpos.mpr (Nat.cast_nonneg a)).trans (Nat.cast_nonneg a))] at hv
  have hm (s : ℝ) := H.order _ (Orbit.timeAct_mem hν hS hp hP s)
  have hb (n : ℕ) : ∀ᵐ s ∂volume.restrict (band a), ‖q n s‖ ≤ q 0 s := by
    filter_upwards [hv] with s hs
    have he (j : ℕ) : H.limitRow P j s ≤ f s :=
      ge_of_tendsto hs.2 ((eventually_ge_atTop j).mono fun _ hj => hm s hj)
    unfold q
    rw [Real.norm_eq_abs, abs_abs]
    rw [abs_of_nonneg (sub_nonneg.mpr (he n)), abs_of_nonneg (sub_nonneg.mpr (he 0))]
    exact sub_le_sub le_rfl (hm s (Nat.zero_le n))
  have hl : ∀ᵐ s ∂volume.restrict (band a), Tendsto (fun n => q n s) atTop (𝓝 0) := by
    filter_upwards [hv] with s hs
    simpa only [q, f, limitRow, sub_self, abs_zero] using (hs.2.const_sub (δ (Orbit.timeAct p s P))).abs
  simpa only [mass, q, f, integral_zero] using
    tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) (q 0)
      (fun n => (hi n).1) (hi 0) hb hl

/-- On a fixed arm, uniform convergence supplies a constant bound on
the tail of the realizing sequence. -/
theorem row_mass (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P))
    (n a : ℕ) (hi : ∀ᶠ i in atTop, IntegrableOn (H.row t n i) (band a)) :
    Tendsto (fun i => mass a (fun s => H.limitRow P n s - H.row t n i s)) atTop (𝓝 0) := by
  let q i s := |H.limitRow P n s - H.row t n i s|
  have hu : TendstoUniformlyOn (H.row t n) (H.limitRow P n) atTop (band a) :=
    H.uniform hν hS hp ht hl n isCompact_Icc
  have hv : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hf := H.limit_integrable hν hS hp (P := P) ⟨_, hv, hl⟩ n a
  have hm : ∀ᶠ i in atTop, AEStronglyMeasurable (q i) (volume.restrict (band a)) :=
    hi.mono fun _ h => ((hf.sub h).abs).1
  have hb : ∀ᶠ i in atTop, ∀ᵐ s ∂volume.restrict (band a), ‖q i s‖ ≤ 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with i hi'
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [q, Real.norm_eq_abs, abs_abs, Real.dist_eq] using (hi' s hs).le
  have ht' : ∀ᵐ s ∂volume.restrict (band a), Tendsto (fun i => q i s) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [sub_self, abs_zero] using ((hu.tendsto_at hs).const_sub (H.limitRow P n s)).abs
  simpa only [mass, q, integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      hm hb (integrableOn_const measure_Icc_lt_top.ne) ht'

end Secant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
