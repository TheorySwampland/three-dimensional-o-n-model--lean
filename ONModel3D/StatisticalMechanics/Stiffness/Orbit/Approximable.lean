module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Contact

/-! The weights of the first variation of the half energy are limits of smooth tests in
the square norm, and the third variation is small, continuity/orbit-score.md, (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator)
open Joint (Compact grad div dot bondWeight slope angle bondSum cur covariance HasSystems HasSpinPair
  IsApproximable)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair newtonPair_smul_right)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β K κ c m a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {r : Scale} {b : RealTest}

theorem covariance_cur (κ c m a : ℝ) (u v : Fin 3 → RealTest) :
    covariance κ c m a (cur u) (cur v) = κ * dot u v + (c - κ) * newtonPair (div u) (div v) := by
  have h (g : RealTest) : newtonPair g (0 : RealTest) = 0 := by
    rw [← zero_smul ℝ (0 : RealTest), newtonPair_smul_right, zero_mul]
  change κ * dot u v + (c - κ) * newtonPair (div u) (div v) -
    m * (newtonPair (div u) 0 + newtonPair (div v) 0) + a * newtonPair 0 0 = _
  rw [h, h, h]
  ring

/-- The weights of the first variation are limits of smooth tests. -/
theorem exists_approximable (κ c m a : ℝ) (hb : HasCompactSupport (⇑b))
    {P : Scale → Finset LatticeBond} (hP : ∀ r, Covers (P r) r b hb) :
    ∃ V, IsApproximable κ c m a P (fun r => halfWeight r b) V := by
  obtain ⟨K, hK, hKt⟩ := eventually_tame b
  have hg := Joint.compact_grad hb
  let u (η : ℝ) := cutField (below η) (grad b)
  let q (η : ℝ) := covariance κ c m a (cur (u η)) (cur (u η))
  have hu (η : ℝ) : Compact (u η) := compact_cutField _ hg
  have h1 (η : ℝ) : dot (u η) (u η) ≤ dot (grad b) (grad b) := by
    refine Finset.sum_le_sum fun i _ => integral_mono (Joint.integrable_mul _ _)
      (Joint.integrable_mul _ _) fun z => ?_
    change cut (below η) (grad b i) z * cut (below η) (grad b i) z ≤ _
    rw [cut_apply (contDiff_below η) (hg i)]
    have h2 : below η (z 0) ^ 2 ≤ 1 := pow_le_one₀ (below_nonneg _ _) (below_le_one _ _)
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_self_nonneg (grad b i z))]
  let Q := (|κ| + |c - κ|) * dot (grad b) (grad b)
  have h2 (η : ℝ) : q η ∈ Set.Icc (-Q) Q := by
    refine abs_le.mp ?_
    have h3 := Joint.dot_self_nonneg (u η)
    have h4 := Joint.newtonPair_nonneg (Joint.compact_div (hu η))
    have h5 := (Joint.newtonPair_div_le (hu η)).trans (h1 η)
    simp only [q, covariance_cur]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg h4]
    exact (add_le_add (mul_le_mul_of_nonneg_left (h1 η) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h5 (abs_nonneg _))).trans (le_of_eq (by simp only [Q]; ring))
  obtain ⟨V, -, hV⟩ := (isCompact_Icc (a := -Q) (b := Q)).exists_mapClusterPt (f := 𝓝[>] (0:ℝ))
    (u := q) (tendsto_principal.mpr (.of_forall h2))
  refine ⟨V, fun δ hδ => ?_, ⟨K, ?_⟩, fun ε hε => ?_⟩
  · have h3 := (tendsto_tick.const_mul K).eventually
      (eventually_le_nhds (show K * 0 < δ by rwa [mul_zero]))
    filter_upwards [hKt K le_rfl, h3] with r h4 h5 p _
    exact (h4.half_single p).trans h5
  · filter_upwards [hKt K le_rfl] with r h4
    exact h4.half_square (P r)
  · have h3 := hV.frequently (Metric.closedBall_mem_nhds V hε)
    obtain ⟨η, h4, h5⟩ := (h3.and_eventually (halfWeight_near hb hε)).exists
    refine ⟨u η, hu η, by simpa [Real.dist_eq] using h4, ?_⟩
    filter_upwards [h5] with r h6
    refine ⟨fun p hp => (hP r).gradient p fun h0 => hp ?_, h6 (P r)⟩
    change tick r * cut (below η) (grad b p.2) _ = 0
    rw [cut_apply (contDiff_below η) (hg p.2), h0, mul_zero, mul_zero]

/-- The third variation is small. -/
theorem IsTame.third_le (hr : IsTame r b K) (hβ : 0 < β) (hb : HasCompactSupport (⇑b))
    (B : Generator N) (P : Finset LatticeBond) (σ : SpinConfiguration N) :
    |third β B P (angle r b hb) (angle r b hb) σ| ≤ bondBound B * (β * (K * (K * tick r))) := by
  refine (abs_bondTotal_le 3 P _ σ).trans (mul_le_mul_of_nonneg_left ?_ (bondBound_pos B).le)
  have h0 : 0 ≤ K * tick r := (abs_nonneg _).trans (hr.single (0, 0))
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hr.square P) h0) hβ.le
  refine le_trans ?_ h1
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [abs_next, abs_next, abs_next, difference_angle, abs_neg, mul_assoc, mul_assoc]
  refine mul_le_mul (abs_share_le hβ e) ?_ (by positivity) hβ.le
  rw [← mul_assoc, abs_mul_abs_self, ← sq]
  exact mul_le_mul_of_nonneg_left (hr.single e) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
