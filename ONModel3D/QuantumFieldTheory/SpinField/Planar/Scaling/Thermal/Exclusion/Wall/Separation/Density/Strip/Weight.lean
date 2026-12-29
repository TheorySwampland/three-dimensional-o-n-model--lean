module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Tilt
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Reading

/-! Even-moment estimates under the nonnegative two-point insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Displacement.Odd (bounded_pow)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {Z X : ι → Reading}

theorem tilt_finite {Z : Reading} (hz : IsBoundedObservable Z) : IsFiniteMeasure (tilt Z) :=
  isFiniteMeasure_withDensity_ofReal (hz.integrable (freeState betaChi)).hasFiniteIntegral

theorem all_tilt {Z X : Reading} (hz : IsBoundedObservable Z) (hx : IsBoundedObservable X) :
    All (tilt Z) X := by
  let _ := tilt_finite hz
  refine ⟨hx.1, fun n => ?_⟩
  obtain ⟨hm,C,hC⟩ := bounded_pow hx (2*n)
  have hi := Integrable.of_bound (μ := tilt Z) hm.aestronglyMeasurable C
    (.of_forall fun σ => by simpa only [Real.norm_eq_abs] using hC σ)
  simpa only [(even n).pow_abs] using hi

theorem tilt_mass {Z : Reading} (hz : IsBoundedObservable Z) (hp : ∀ σ, 0 ≤ Z σ) :
    (tilt Z Set.univ).toReal = ∫ σ, Z σ ∂vacuum := by
  simpa [measureReal_def] using tilted hz.1 hp (fun _ => 1)

theorem power_le {Z X : Reading} {C : ℝ} (hm : Measurable Z) (hp : ∀ σ, 0 ≤ Z σ)
    (n : ℕ) (hb : (∫ σ, Z σ * X σ ^ (2*n) ∂vacuum)^2 ≤ C *
      ∫ σ, (X σ ^ (2*n))^2 ∂vacuum) :
    energy (tilt Z) X n ≤ Real.sqrt (C * energy vacuum X (2*n)) := by
  unfold energy
  rw [tilted hm hp]
  apply Real.le_sqrt_of_sq_le
  convert hb using 4; rw [← pow_mul]; ring

theorem bounded_tilt (hz : ∀ i, IsBoundedObservable (Z i))
    (hx : ∀ i, IsBoundedObservable (X i)) {C : ℝ} (hC : 0 ≤ C)
    (hpay : ∀ n, ∀ᶠ i in l,
      energy (tilt (Z i)) (X i) n ≤ Real.sqrt (C * energy vacuum (X i) (2*n)))
    (hb : ∀ n, ∃ B : ℝ, ∀ᶠ i in l, energy vacuum (X i) n ≤ B) :
    Bounded l (fun i => tilt (Z i)) X := by
  refine ⟨fun i => all_tilt (hz i) (hx i), fun n => ?_⟩
  obtain ⟨B,hB⟩ := hb (2*n)
  refine ⟨Real.sqrt (C*B),?_⟩
  filter_upwards [hpay n,hB] with i hi hj
  exact hi.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hj hC))

theorem vanishes_tilt (hz : ∀ i, IsBoundedObservable (Z i))
    (hx : ∀ i, IsBoundedObservable (X i)) {C : ℝ}
    (hpay : ∀ n, ∀ᶠ i in l,
      energy (tilt (Z i)) (X i) n ≤ Real.sqrt (C * energy vacuum (X i) (2*n)))
    (hl : ∀ n > 0, Tendsto (fun i => energy vacuum (X i) n) l (𝓝 0)) :
    Vanishes l (fun i => tilt (Z i)) X := by
  refine ⟨fun i => all_tilt (hz i) (hx i), fun n hn => ?_⟩
  have ht := ((hl (2*n) (by omega)).const_mul C).sqrt
  exact squeeze_zero' (.of_forall fun i => energy_nonneg (tilt (Z i)) (X i) n) (hpay n)
    (by simpa only [mul_zero,Real.sqrt_zero] using ht)

theorem tendsto_curry_of_iterated {α : Type*} {t : Filter α}
    {F : ℕ × α → ℝ} {g : ℕ → ℝ} {b : ℝ}
    (hF : ∀ n, Tendsto (fun i => F (n,i)) t (𝓝 (g n)))
    (hg : Tendsto g atTop (𝓝 b)) : Tendsto F (atTop.curry t) (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [Metric.tendsto_nhds.mp hg (ε/2) (half_pos hε)] with n hn
  filter_upwards [Metric.tendsto_nhds.mp (hF n) (ε/2) (half_pos hε)] with i hi
  exact (dist_triangle _ (g n) _).trans_lt (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
