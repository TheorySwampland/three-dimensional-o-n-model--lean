module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure

/-! Lattice sums of compactly supported windows, the pairing of two
nonnegative windows when the two-point function is almost constant between
them, and the corresponding estimate of the Newton pairing,
large-charge/exponent.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair integrable_newton_pair)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology Pointwise

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem riemann {f : Point 2 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n : ℕ => (∑' x : Site, f (latticePoint ((n:ℝ)⁻¹) x)) / (n:ℝ)^3) atTop
      (𝓝 (∫ x, f x)) := by
  obtain ⟨B,hB⟩ := hc.isBounded.subset_closedBall 0
  have hz (x : Point 2) (hx : x ∉ Metric.closedBall 0 B) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hB h)
  have h := tendsto_tsum_div_pow_atTop_integral (Metric.closedBall (0 : Point 2) B) f hf
    Metric.isBounded_closedBall measurableSet_closedBall
    ((convex_closedBall _ _).addHaar_frontier volume)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : NeZero n := ⟨hn⟩
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hinj : Function.Injective (latticePoint ((n:ℝ)⁻¹)) := by
    intro x y hxy
    funext i
    have := congrFun hxy i
    simp only [latticePoint, mul_right_inj' (inv_ne_zero hn'), Int.cast_inj] at this
    exact this
  let s : Set (Point 2) := Metric.closedBall 0 B ∩
    (n:ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) : Set (Point 2))
  change (∑' x : s, f x) / _ = _
  rw [tsum_subtype]
  congr 1
  have hr : Function.support (s.indicator f) ⊆ Set.range (latticePoint ((n:ℝ)⁻¹)) := by
    intro x hx
    have hx' := (Set.mem_of_indicator_ne_zero hx).2
    choose z hz using BoxIntegral.unitPartition.mem_smul_span_iff.mp hx'
    refine ⟨z,funext fun i => ?_⟩
    have := hz i
    simp only [eq_intCast] at this
    rw [latticePoint, this, inv_mul_cancel_left₀ hn']
  refine (hinj.tsum_eq hr).symm.trans (tsum_congr fun x => ?_)
  by_cases hx : latticePoint ((n:ℝ)⁻¹) x ∈ Metric.closedBall (0 : Point 2) B
  · have hm : latticePoint ((n:ℝ)⁻¹) x ∈ s := by
      refine Set.mem_inter hx (BoxIntegral.unitPartition.mem_smul_span_iff.mpr fun i => ⟨x i,?_⟩)
      simp [latticePoint, mul_inv_cancel_left₀ hn']
    exact Set.indicator_of_mem hm f
  · have hm : latticePoint ((n:ℝ)⁻¹) x ∉ s := fun h => hx (Set.mem_of_mem_inter_left h)
    rw [Set.indicator_of_notMem hm, hz _ hx]

theorem finite_sample {f : Point 2 → ℝ} (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) :
    ∃ S : Finset Site, ∀ x ∉ S, f (latticePoint a x) = 0 := by
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  obtain ⟨n,hn⟩ := exists_nat_ge (B / a)
  refine ⟨box n,fun x hx => ?_⟩
  by_contra h
  refine hx (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp ?_))
  have h1 := (norm_le_pi_norm (latticePoint a x) i).trans (hB _ (subset_tsupport _ h))
  rw [latticePoint, norm_mul, Real.norm_of_nonneg ha.le, Real.norm_eq_abs] at h1
  have h2 : |(x i : ℝ)| ≤ n := ((le_div_iff₀' ha).mpr h1).trans hn
  exact_mod_cast h2

/-- A pairing across a region where the two-point function is `g` up to `δ`. -/
theorem pair_close (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}
    (hF : IsLatticeField (varianceUnit ν hg) F) (a : Spacing) (i : Fin N) {u v : RealTest}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (hcu : HasCompactSupport (⇑u))
    (hcv : HasCompactSupport (⇑v)) {g δ : ℝ}
    (hδ : ∀ x y : Site, u (latticePoint a.val x) ≠ 0 → v (latticePoint a.val y) ≠ 0 →
      |spinTwoPoint ν (y-x) - g| ≤ δ) :
    |N * (∫ σ, F a σ (componentTest i u) * F a σ (componentTest i v) ∂ν.toMeasure) -
      g * (amplitude ν (meshRadius a)^2 * ((∑' x : Site, u (latticePoint a.val x)) *
        ∑' y : Site, v (latticePoint a.val y)))| ≤
      δ * (amplitude ν (meshRadius a)^2 * ((∑' x : Site, u (latticePoint a.val x)) *
        ∑' y : Site, v (latticePoint a.val y))) := by
  classical
  obtain ⟨S,hS⟩ := finite_sample hcu a.property
  obtain ⟨T,hT⟩ := finite_sample hcv a.property
  let A := amplitude ν (meshRadius a)
  let c (x y : Site) := A^2 * (u (latticePoint a.val x) * v (latticePoint a.val y))
  have hc (x y : Site) : 0 ≤ c x y := mul_nonneg (sq_nonneg _) (mul_nonneg (hu _) (hv _))
  have hm : A^2 * ((∑' x : Site, u (latticePoint a.val x)) * ∑' y : Site, v (latticePoint a.val y)) =
      ∑ x ∈ S, ∑ y ∈ T, c x y := by
    rw [tsum_eq_sum fun x hx => hS x hx, tsum_eq_sum fun x hx => hT x hx, Finset.sum_mul_sum,
      Finset.mul_sum]
    simp only [Finset.mul_sum, c]
  have hp : (N:ℝ) * (∫ σ, F a σ (componentTest i u) * F a σ (componentTest i v) ∂ν.toMeasure) =
      ∑ x ∈ S, ∑ y ∈ T, c x y * spinTwoPoint ν (y-x) := by
    have hl := tendsto_cutoff_pair hF a i u v
    have he : ∀ᶠ U in atTop, (∫ σ, cutoff ν a i u U σ * cutoff ν a i v U σ ∂ν.toMeasure) =
        (∑ x ∈ S, ∑ y ∈ T, c x y * spinTwoPoint ν (y-x)) / N := by
      filter_upwards [eventually_ge_atTop S, eventually_ge_atTop T] with U hSU hTU
      rw [hs.integral_cutoff_pair ht]
      congr 1
      have h1 (x y : Site) : sampleCoeff ν a u x * sampleCoeff ν a v y * spinTwoPoint ν (y-x) =
          c x y * spinTwoPoint ν (y-x) := by
        simp only [sampleCoeff, c, A]
        ring
      simp only [h1]
      refine (Finset.sum_subset hSU fun x _ hx => Finset.sum_eq_zero fun y _ => ?_).symm.trans
        (Finset.sum_congr rfl fun x _ => (Finset.sum_subset hTU fun y _ hy => ?_).symm)
      · simp [c, hS x hx]
      · simp [c, hT y hy]
    rw [tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds he]
    field_simp
  rw [hm, hp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [mul_comm g, ← mul_sub, abs_mul, abs_of_nonneg (hc x y), mul_comm δ]
  by_cases h : c x y = 0
  · simp [h]
  · have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2)
    exact mul_le_mul_of_nonneg_left (hδ x y h1.1 h1.2) (hc x y)

theorem newton_close {u v : RealTest} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) {g δ : ℝ}
    (hδ : ∀ x y : Point 2, u x ≠ 0 → v y ≠ 0 →
      |(4 * Real.pi * Real.sqrt (∑ i, (x i - y i)^2))⁻¹ - g| ≤ δ) :
    |newtonPair u v - g * ((∫ x, u x) * ∫ y, v y)| ≤ δ * ((∫ x, u x) * ∫ y, v y) := by
  have hi : Integrable (fun p : Point 2 × Point 2 => u p.1 * v p.2) :=
    u.integrable.mul_prod v.integrable
  have hp : (∫ x, u x) * ∫ y, v y = ∫ p : Point 2 × Point 2, u p.1 * v p.2 :=
    (integral_prod_mul (μ := volume) (ν := volume) (⇑u) (⇑v)).symm
  rw [hp, ← integral_const_mul, ← integral_const_mul, newtonPair,
    ← integral_sub (integrable_newton_pair u v) (hi.const_mul g)]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul δ) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, div_eq_mul_inv, mul_comm g, ← mul_sub, abs_mul,
    abs_of_nonneg (mul_nonneg (hu _) (hv _)), mul_comm δ]
  by_cases h : u p.1 * v p.2 = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hδ _ _ (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2)
      (mul_nonneg (hu _) (hv _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
