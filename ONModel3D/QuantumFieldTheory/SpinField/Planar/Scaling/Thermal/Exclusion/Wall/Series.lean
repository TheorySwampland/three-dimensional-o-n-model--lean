module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Heat
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! A single charged insertion disappears at arbitrarily large fixed
real doses. Both the coefficient estimates and the finite-order
preparations use the original source in the critical state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter MeasureTheory PowerSeries
open NonGaussian (betaChi)
open Thermal.Dose (term value)
open scoped Topology

variable {Ω ι : Type*} {B K : ℕ} {l : Filter ι}
  {n : ι → ℕ} {T : ℕ → ℝ} {f : ι → Frame Ω}

/-- Physical inputs for a fixed near source. A common formal multiplier
is allowed, for example the exponential of the negative truncated vacuum
cumulants. Its coefficients need not be uniformly bounded on their own. -/
structure Series (l : Filter ι) (B K : ℕ) (T : ℕ → ℝ) (n : ι → ℕ) (f : ι → Frame Ω) where
  A : ι → PowerSeries ℝ
  C : ℝ
  c : ℝ
  positive : 0 < C
  decay : 0 < c
  constant : ∀ᶠ i in l, constantCoeff (A i) = 1
  vacuum_bound : ∀ᶠ i in l, ∀ k, ‖coeff k (series B K T (n i) (A i) 1)‖ ≤ majorant C c k
  source_bound : ∀ᶠ i in l, ∀ k,
    ‖coeff k (series B K T (n i) (A i) (f i).pair.X)‖ ≤ majorant C c k
  single : Tendsto (fun i => ∫ σ, (f i).pair.X σ ∂vacuum) l (𝓝 0)
  prepare : ∀ k, ∀ ε > (0 : ℝ), ∃ D : ℝ, ∀ᶠ i in l, ∃ U : Observable,
    (∫ σ, (f i).pair.X σ * U σ ^ 2 ∂vacuum) ≤ D ∧
    |coeff k (series B K T (n i) (A i) (f i).pair.X) -
      ∫ σ, (f i).pair.X σ * U σ ∂vacuum| ≤ ε

namespace Series

private theorem first (p : Pair) (U : Observable) :
    |∫ σ, p.X σ * U σ ∂vacuum| ≤
      Real.sqrt (∫ σ, p.X σ ∂vacuum) * Real.sqrt (∫ σ, p.X σ * U σ ^ 2 ∂vacuum) := by
  let W : Observable := ⟨fun σ => Real.sqrt (p.X σ), p.X.continuous.sqrt⟩
  have h := OrderedPhase.Wick.abs_integral_mul_le_sqrt (f := W) (g := fun σ => W σ * U σ)
    (integrable (W ^ 2)) (integrable ((W * U) ^ 2))
  have he (σ : SpinConfiguration 2) : W σ ^ 2 = p.X σ := Real.sq_sqrt (p.near_nonneg σ)
  simpa only [mul_pow, ← mul_assoc, ← sq, he] using h

variable (s : Series l B K T n f)

/-- The cost of preparing a magnetic observable may diverge with the
accuracy. Only the first moment of the source tends to zero. -/
theorem coeff_zero (k : ℕ) :
    Tendsto (fun i => coeff k (series B K T (n i) (s.A i) (f i).pair.X)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨D, hD⟩ := s.prepare k _ (half_pos hε)
  have ht : Tendsto (fun i => Real.sqrt (∫ σ, (f i).pair.X σ ∂vacuum) *
      Real.sqrt D) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using s.single.sqrt.mul_const (Real.sqrt D)
  filter_upwards [hD, ht.eventually_lt_const (half_pos hε)] with i hi h
  obtain ⟨U, hu, he⟩ := hi
  have hl := (first (f i).pair U).trans_lt ((mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _)).trans_lt h)
  rw [Real.dist_eq]
  refine (abs_sub_le _ (∫ σ, (f i).pair.X σ * U σ ∂vacuum) _).trans_lt ?_
  rw [sub_zero]
  exact (add_lt_add_of_le_of_lt he hl).trans_eq (add_halves ε)

theorem numerator (q : ℝ) :
    Tendsto (fun i => value (series B K T (n i) (s.A i) (f i).pair.X) q) l (𝓝 0) := by
  simpa only [mul_zero, tsum_zero] using value_limit s.positive s.decay s.source_bound
    (a := fun _ => 0) s.coeff_zero q

variable [MeasurableSpace Ω] {v : Belt Ω B K} {b d : ℝ}

/-- A nonzero denominator limit suffices at this one dose. -/
theorem vanish {m : Filter ι} (hm : m ≤ l)
    (hg : ∀ᶠ i in l, Geometry (f i).pair B K (n i)) {q z : ℝ}
    (hp : ∀ᶠ i in m, (heated v T (n i) q).toMeasure.map v.spin =
      (Ring.Lattice.state K (Ring.radius B K (n i)) (temperature betaChi T (n i) q)).toMeasure)
    (hz : z ≠ 0)
    (hd : Tendsto (fun i => value (series B K T (n i) (s.A i) 1) q) m (𝓝 z)) :
    Tendsto (reading v (fun i => (f i).trial v (n i) b d) T n q false) m (𝓝 0) := by
  have hr := (((s.numerator q).mono_left hm).div hd hz).const_mul (nearScale B K d)
  rw [zero_div, mul_zero] at hr
  apply hr.congr'
  filter_upwards [hg.filter_mono hm, hp, s.source_bound.filter_mono hm,
    s.vacuum_bound.filter_mono hm, hd.eventually_ne hz] with i hi hi' hs hv hne
  exact (hi.read_eq (f := f i) rfl hi' (summable_at_dose s.positive s.decay hs q)
    (summable_at_dose s.positive s.decay hv q) hne).symm

include s in
/-- One common subfilter and an unbounded set of fixed real doses.
No lower bound on a heated partition function is needed. -/
theorem frequently [l.NeBot] (hT : Tendsto (T ∘ n) l atTop)
    (hg : ∀ᶠ i in l, Geometry (f i).pair B K (n i))
    (hp : ∀ᶠ i in l, ∀ u ∈ Set.Icc (betaChi / 2) betaChi,
      (v.law (n i) u).toMeasure.map v.spin =
        (Ring.Lattice.state K (Ring.radius B K (n i)) u).toMeasure) :
    ∃ᶠ q : ℝ in atTop, ∃ e,
      Tendsto (reading v (fun i => (f i).trial v (n i) b d) T n q e)
        (Ultrafilter.of l : Filter ι) (𝓝 0) := by
  have hd := denominator s.positive s.decay s.vacuum_bound
    (s.constant.mono fun i hi => series_zero B K T (n i) hi)
  refine (hd.and_eventually (eventually_gt_atTop 0)).mono fun q hq => ?_
  obtain ⟨⟨z, hz, ht⟩, hq⟩ := hq
  refine ⟨false, s.vanish (Ultrafilter.of_le _) hg ?_ hz ht⟩
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [hp, hT.eventually_gt_atTop 0,
    (hT.const_div_atTop q).eventually_lt_const (half_pos NonGaussian.Threshold.betaChi_pos)]
    with i hi hu hr
  exact hi _ ⟨by unfold temperature; dsimp only [Function.comp_apply] at hr; linarith,
    sub_le_self _ (div_nonneg hq.le hu.le)⟩

end Series
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
