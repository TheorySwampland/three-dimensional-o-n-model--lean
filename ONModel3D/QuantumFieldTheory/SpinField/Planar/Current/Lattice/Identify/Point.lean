module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Vector

/-!
# From windows to points

The windows shrink to the points of a word. A vector which reads all
windows above the plane then reads all words above the plane.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension magneticExtension_conformal)
open Stress.Insertion.Radial (external state_smooth)
open Stress.Shear.Positive (Magnetic outside)
open Stress.Shear.Net.Window (radial Exterior exterior_inner)
open Current.Lattice.Bound (IsLimit)
open Stress.Multiple.Expansion.Window (Block)
open ConstructiveQFT.Model.Ising3D.ScalingLimit hiding radius
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ} {α : ℕ → Spacing} {G : Mixed}
    {n : ℕ} {y : Config 2 n}

theorem outer_nonzero (hy : y ∈ Outer n) (k : Fin n) : y k ≠ 0 := fun h => by
  have := hy.2 k
  rw [h] at this
  norm_num [radius] at this

theorem outside_continuousAt (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hy : y ∈ Outer n) : ContinuousAt (outside K Δ l) y := by
  have hi : ContinuousAt (fun u : Config 2 n => inversion ∘ u) y :=
    continuousAt_pi.mpr fun k => (inversion_analytic (outer_nonzero hy k)).continuousAt.comp
      (f := fun u : Config 2 n => u k) (continuous_apply k).continuousAt
  have hs := (state_smooth hc l (external l hy.1 hy.2).good).continuousAt.comp
    (f := fun u : Config 2 n => inversion ∘ u) (x := y) hi
  have hw : ContinuousAt (fun u : Config 2 n => ∏ k, radius (inversion (u k)) ^ (2 * Δ)) y :=
    tendsto_finsetProd _ fun k _ => (power_analytic (outer_nonzero hy k) Δ).continuousAt.comp
      (f := fun u : Config 2 n => u k) (continuous_apply k).continuousAt
  exact hw.smul hs

theorem center_analytic (hG : IsLimit ν z α G) (i : Fin 3) (l : Fin n → Fin 2) (hy : y ∈ Outer n) :
    AnalyticAt ℝ (fun u : Config 2 n => G (n + 1) (single_label i l) (Fin.cons 0 u)) y := by
  have hi : Function.Injective (Fin.cons 0 y : Config 2 (n + 1)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => outer_nonzero hy k hk, hy.1⟩
  have hc : AnalyticAt ℝ (fun u : Config 2 n => (Fin.cons 0 u : Config 2 (n + 1))) y := by
    refine AnalyticAt.pi (Fin.cases ?_ fun k => ?_)
    · simp only [Fin.cons_zero]
      exact analyticAt_const
    · simp only [Fin.cons_succ]
      exact (ContinuousLinearMap.proj k : Config 2 n →L[ℝ] Point 2).analyticAt y
  exact (hG.analytic _ _ _ hi).comp
    (f := fun u : Config 2 n => (Fin.cons 0 u : Config 2 (n + 1))) hc

theorem bump_integrable (hr : 0 < r) {φ : Config 2 n → ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall y r)) :
    Integrable fun u => configBump y r hr u * φ u := by
  have hc : Continuous (configBump y r hr) :=
    continuous_finsetProd _ fun k _ => (unitBumpTest (y k) r hr).continuous.comp (continuous_apply k)
  have hs : Function.support (fun u => configBump y r hr u * φ u) ⊆ Metric.closedBall y r :=
    fun u hu => configBump_support y r hr (left_ne_zero_of_mul hu)
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    ((hc.continuousOn.mul hφ).integrableOn_compact (isCompact_closedBall y r))

/-- Small windows around a word above the plane. -/
theorem bump_aloft (l : Fin n → Fin 2) (hr : 0 < r)
    (hb : ∀ u ∈ Metric.closedBall y r, u ∈ Outer n ∧ Upward u) :
    Exterior ⟨n, l, fun k => unitBumpTest (y k) r hr⟩ ∧
      ∀ k, Above (unitBumpTest (y k) r hr) := by
  have hs (k : Fin n) : tsupport ⇑(unitBumpTest (y k) r hr) ⊆ Metric.closedBall (y k) r :=
    closure_minimal (isUnitBumpAt_unitBumpTest _ r hr).support Metric.isClosed_closedBall
  have hc (k : Fin n) : HasCompactSupport ⇑(unitBumpTest (y k) r hr) :=
    (isUnitBumpAt_unitBumpTest _ r hr).hasCompactSupport
  have hu (k : Fin n) (v : Point 2) (hv : v ∈ Metric.closedBall (y k) r) :
      Function.update y k v ∈ Metric.closedBall y r := by
    refine Metric.mem_closedBall.mpr ((dist_pi_le_iff hr.le).mpr fun j => ?_)
    by_cases hj : j = k
    · subst j
      rw [Function.update_self]
      exact hv
    · rw [Function.update_of_ne hj, dist_self]
      exact hr.le
  refine ⟨⟨hc, fun k v hv => ?_, fun j k hjk => ?_⟩, fun k => ⟨hc k, fun v hv => ?_⟩⟩
  · have h := (hb _ (hu k v (hs k hv))).1.2 k
    rwa [Function.update_self] at h
  · refine Set.disjoint_left.mpr fun v hj hk => ?_
    let w : Config 2 n := fun m => if m = j ∨ m = k then v else y m
    have hw : w ∈ Metric.closedBall y r := by
      refine Metric.mem_closedBall.mpr ((dist_pi_le_iff hr.le).mpr fun m => ?_)
      by_cases hm : m = j ∨ m = k
      · simp only [w, ite_eq_left hm]
        rcases hm with rfl | rfl
        · exact hs _ hj
        · exact hs _ hk
      · simp only [w, ite_eq_right hm, dist_self]
        exact hr.le
    exact hjk ((hb w hw).1.1 (by simp [w]))
  · have h := (hb _ (hu k v (hs k hv))).2 k
    rwa [Function.update_self] at h

/-- A vector reading the windows above the plane reads the words there. -/
theorem read_upward (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hG : IsLimit ν z α G) (i : Fin 3)
    {v : Magnetic K Δ}
    (hv : ∀ a : Aloft, ⟪v, radial K Δ (a.val.invert Δ)⟫ = smear G i a.val 0)
    (l : Fin n → Fin 2) (hy : y ∈ Outer n) (hu : Upward y) :
    ⟪v, outside K Δ l y⟫ = G (n + 1) (single_label i l) (Fin.cons 0 y) := by
  have hc := magneticExtension_conformal hν hS h
  let f (u : Config 2 n) : ℝ := ⟪v, outside K Δ l u⟫
  let F (u : Config 2 n) : ℝ := G (n + 1) (single_label i l) (Fin.cons 0 u)
  have hf (u) (hu : u ∈ Outer n) : ContinuousAt f u :=
    continuousAt_const.inner (outside_continuousAt hc l hu)
  have hF (u) (hu : u ∈ Outer n) : ContinuousAt F u := (center_analytic hG i l hu).continuousAt
  rw [← sub_eq_zero]
  refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have hn : ∀ᶠ u in 𝓝 y, (u ∈ Outer n ∧ Upward u) ∧ |(f u - F u) - (f y - F y)| ≤ ε := by
    have h₁ : ∀ᶠ u in 𝓝 y, u ∈ Outer n := (outer_open n).mem_nhds hy
    have h₂ : ∀ᶠ u in 𝓝 y, Upward u := (upward_open n).mem_nhds hu
    have h₃ := Metric.tendsto_nhds.mp ((hf y hy).sub (hF y hy)) ε hε
    exact (h₁.and h₂).and (h₃.mono fun u hu => le_of_lt hu)
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let w := configBump y r hr
  have hcf : ContinuousOn f (Metric.closedBall y r) :=
    fun u hu => (hf u (hb hu).1.1).continuousWithinAt
  have hcF : ContinuousOn F (Metric.closedBall y r) :=
    fun u hu => (hF u (hb hu).1.1).continuousWithinAt
  have ha := bump_aloft l hr fun u hu => (hb hu).1
  have he : (∫ u, w u * f u) = ∫ u, w u * F u :=
    (exterior_inner hc v ha.1).symm.trans (hv ⟨_, ha⟩)
  have hz : (∫ u, w u * (f u - F u)) = 0 := by
    simp only [mul_sub]
    rw [integral_sub (bump_integrable hr hcf) (bump_integrable hr hcF), he, sub_self]
  have hw : Integrable w := configBump_integrable y r hr
  have hm : ∫ u, w u = 1 := configBump_mass y r hr
  have hd : -(f y - F y) = ∫ u, w u * ((f u - F u) - (f y - F y)) := by
    have h₁ : Integrable fun u => w u * (f u - F u) := bump_integrable hr (hcf.sub hcF)
    simp only [mul_sub (w _) (f _ - F _)]
    rw [integral_sub h₁ (hw.mul_const _), hz, integral_mul_const, hm, one_mul, zero_sub]
  change |f y - F y| ≤ ε
  rw [← abs_neg, hd]
  have hq := norm_integral_le_of_norm_le (hw.mul_const ε)
    (f := fun u => w u * ((f u - F u) - (f y - F y))) (.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (configBump_nonneg y r hr u)]
      by_cases h₀ : configBump y r hr u = 0
      · change configBump y r hr u * _ ≤ configBump y r hr u * ε
        rw [h₀, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hb (configBump_support y r hr h₀)).2
          (configBump_nonneg y r hr u))
  rwa [integral_mul_const, hm, one_mul] at hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
