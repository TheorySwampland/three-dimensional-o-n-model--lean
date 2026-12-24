module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Value

/-! The plane prediction of the current without its spin part is orthogonal to every
spin field in the limit, continuity/ordered-current.md, (5). A test is divided into
two sides and a thin layer around the plane. On each side the prediction is replaced
by the reading or by its mirror image. The layer has small Newton energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Compact Test div cur spin jointField covariance residual HasSystems HasSpinPair)
open Markov (level lower mirror reindex)
open CenterPlane (observed observed_le)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair integrable_newton_pair)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

theorem abs_integral_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G) (hFb : ∃ c, ∀ ω, |F ω| ≤ c)
    (hGb : ∃ c, ∀ ω, |G ω| ≤ c) :
    |∫ ω, F ω * G ω ∂μ| ≤ Real.sqrt (∫ ω, F ω ^ 2 ∂μ) * Real.sqrt (∫ ω, G ω ^ 2 ∂μ) := by
  have hi {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B) (hAb : ∃ c, ∀ ω, |A ω| ≤ c)
      (hBb : ∃ c, ∀ ω, |B ω| ≤ c) : Integrable (fun ω => A ω * B ω) μ := by
    obtain ⟨c, hc⟩ := bounded_mul hAb hBb
    exact integrable_bounded (hA.mul hB) hc
  have h (t : ℝ) : 0 ≤ (∫ ω, F ω * F ω ∂μ) * (t * t) + (2 * ∫ ω, F ω * G ω ∂μ) * t + ∫ ω, G ω * G ω ∂μ := by
    have h1 : (∫ ω, F ω * F ω ∂μ) * (t * t) + (2 * ∫ ω, F ω * G ω ∂μ) * t + ∫ ω, G ω * G ω ∂μ =
        ∫ ω, (t * t * (F ω * F ω) + 2 * t * (F ω * G ω) + G ω * G ω) ∂μ := by
      have i1 := (hi hF hF hFb hFb).const_mul (t * t)
      have i2 := (hi hF hG hFb hGb).const_mul (2 * t)
      have i3 : Integrable (fun ω => t * t * (F ω * F ω) + 2 * t * (F ω * G ω)) μ := i1.add i2
      rw [integral_add i3 (hi hG hG hGb hGb), integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [h1]
    exact integral_nonneg fun ω => by
      change 0 ≤ t * t * (F ω * F ω) + 2 * t * (F ω * G ω) + G ω * G ω
      nlinarith [sq_nonneg (t * F ω + G ω)]
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  refine Real.abs_le_sqrt ?_
  simp only [sq (F _), sq (G _)]
  linarith

/-- A thin layer of a compact test has small Newton energy. -/
theorem tendsto_newton_strip {g : RealTest} (hg : HasCompactSupport (⇑g)) :
    Tendsto (fun η => newtonPair (cut (strip η) g) (cut (strip η) g)) (𝓝[>] 0) (𝓝 0) := by
  have h (η : ℝ) (x : Point 2) := cut_apply (contDiff_strip η) hg x
  have hn : ∀ᵐ p : Point 2 × Point 2, p.1 0 ≠ 0 := by
    have h1 : ∀ᵐ x : Point 2, x 0 ≠ 0 := Measure.ae_eval_ne (μ := fun _ : Fin 3 => volume) 0 0
    exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Point 2)))
      (ν := (volume : Measure (Point 2)))).ae h1
  have key := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (Point 2 × Point 2))) (l := 𝓝[>] (0:ℝ))
    (F := fun η p => cut (strip η) g p.1 * cut (strip η) g p.2 / (4 * Real.pi * Real.sqrt
      (∑ i, (p.1 i - p.2 i) ^ 2))) (f := fun _ => 0)
    (fun p => ‖g p.1 * g p.2 / (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i) ^ 2))‖)
    (.of_forall fun η => (integrable_newton_pair _ _).aestronglyMeasurable) ?_
    (integrable_newton_pair g g).norm ?_
  · rw [integral_zero] at key
    exact key
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine ae_of_all _ fun p => ?_
    have s1 := strip_mem hη (p.1 0)
    have s2 := strip_mem hη (p.2 0)
    rw [norm_div, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg (4 * Real.pi * Real.sqrt
      (∑ i, (p.1 i - p.2 i) ^ 2)))
    rw [norm_mul, norm_mul (g _), h, h, norm_mul, norm_mul, Real.norm_of_nonneg s1.1,
      Real.norm_of_nonneg s2.1]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) s1.2)
      (mul_le_of_le_one_left (norm_nonneg _) s2.2) (mul_nonneg s2.1 (norm_nonneg _)) (norm_nonneg _)
  · filter_upwards [hn] with p hp
    refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < |p.1 0| / 2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, h1] with η hη h2
    rw [h, strip_zero hη (by linarith), zero_mul, zero_mul, zero_div]

variable {N : ℕ+} {β κ c m a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {u : Fin 3 → RealTest} {g : RealTest}

/-- The prediction of the residual current is orthogonal to the spin field. -/
theorem tendsto_orthogonal (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a) (ha0 : 0 < a) (hu : Compact u) {d : ℝ}
    (hd : d < 0) (hl : ∀ i, IsBelow d (u i)) (hg : HasCompactSupport (⇑g)) :
    Tendsto (fun r => ∫ σ, plain ν (jointField β T (magnetization ν) y r (residual (m / a) u)) σ *
      jointField β T (magnetization ν) y r (spin g) σ ∂ν.toMeasure) atTop (𝓝 0) := by
  let z := magnetization ν
  let v := residual (m / a) u
  have hv : Compact v := Joint.compact_residual _ hu
  let E (w : Test) (r : Scale) : SpinConfiguration N → ℝ := jointField β T z y r w
  have hE (w : Test) (r : Scale) : Continuous (E w r) := Joint.continuous_jointField z y r w
  have hvl (r : Scale) : DependsOn (E v r) (lower 0 0) := dependsOn_joint_lower hT r hd (below_residual hl _)
  have hb (w : Test) (r : Scale) : ∃ c, ∀ σ, |plain ν (E w r) σ| ≤ c :=
    (exists_bound (hE w r)).imp fun c h => abs_cond_le h.2
  have hm (w : Test) (r : Scale) : Measurable (plain ν (E w r)) :=
    (measurable_cond (hE w r)).mono (observed_le N _) le_rfl
  have hi (w : Test) (r : Scale) : Integrable (fun σ => plain ν (E v r) σ * E w r σ) ν.toMeasure := by
    obtain ⟨c, hc⟩ := bounded_mul (hb v r) ((exists_bound (hE w r)).imp fun c h => h.2)
    exact integrable_bounded ((hm v r).mul (hE w r).measurable) hc
  have cspin {f : RealTest} (hf : HasCompactSupport (⇑f)) (u' : Fin 3 → RealTest) (hu' : Compact u') :
      Tendsto (fun r => ∫ σ, E (residual (m / a) u') r σ * E (spin f) r σ ∂ν.toMeasure) atTop (𝓝 0) := by
    have h := hS.tendsto_pair ha (Joint.compact_residual (m / a) hu') (Joint.compact_spin hf)
    rwa [Joint.covariance_residual_spin ha0.ne'] at h
  have left {f : RealTest} {e : ℝ} (he : e < 0) (hf : HasCompactSupport (⇑f)) (hfl : IsBelow e f) :
      Tendsto (fun r => ∫ σ, plain ν (E v r) σ * E (spin f) r σ ∂ν.toMeasure) atTop (𝓝 0) := by
    refine (cspin hf _ (compact_mirrorField hu)).congr fun r => ?_
    have h1 := integral_plain_mul hβ hν (hE v r) (hE (spin f) r) (hvl r)
      (dependsOn_joint_lower hT r he (below_spin hfl))
    simp only [E, joint_reindex hT, v, flip_residual] at h1
    exact h1.symm.trans (integral_mul_cond (observed_le N _) (measurable_cond (hE v r)) (hb v r)
      (hE (spin f) r))
  have right {f : RealTest} {e : ℝ} (he : e < 0) (hf : HasCompactSupport (⇑f))
      (hfl : IsBelow e (mirrorTest f)) :
      Tendsto (fun r => ∫ σ, plain ν (E v r) σ * E (spin f) r σ ∂ν.toMeasure) atTop (𝓝 0) := by
    refine (cspin hf u hu).congr fun r => ?_
    have h1 := integral_plain_reindex hβ hν (hE v r) (hE (spin (mirrorTest f)) r) (hvl r)
      (dependsOn_joint_lower hT r he (below_spin hfl))
    simp only [E, joint_reindex hT, flip_spin, mirrorTest_mirrorTest] at h1
    exact h1.symm
  let A := covariance κ c m a v v + 1
  have hA : 0 < A := by linarith [hS.covariance_nonneg ha hv]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlayer := (tendsto_newton_strip hg).const_mul a
  rw [mul_zero] at hlayer
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη, h1⟩ := (hpos.and (hlayer.eventually
    (gt_mem_nhds (show 0 < (ε / 4) ^ 2 / A by positivity)))).exists
  let g₁ := cut (below η) g
  let g₂ := cut (strip η) g
  let g₃ := cut (fun t => below η (-t)) g
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => below η (-t) := (contDiff_below η).comp contDiff_neg
  have hsum : g = g₁ + (g₂ + g₃) := by
    ext x
    change g x = cut (below η) g x + (cut (strip η) g x + cut (fun t => below η (-t)) g x)
    rw [cut_apply (contDiff_below η) hg, cut_apply (contDiff_strip η) hg, cut_apply hφ hg, strip]
    ring
  have hg₃ : IsBelow (-η) (mirrorTest g₃) := fun x hx => by
    rw [mirrorTest_apply, cut_apply hφ hg, back_zero, neg_neg, below_zero hη hx.le, zero_mul]
  have l1 := left (neg_neg_of_pos hη) (compact_cut (below η) hg) (isBelow_cut hη hg)
  have l3 := right (neg_neg_of_pos hη) (compact_cut (fun t => below η (-t)) hg) hg₃
  have l2 := hS.tendsto_pair ha (Joint.compact_spin (compact_cut (strip η) hg))
    (Joint.compact_spin (compact_cut (strip η) hg))
  rw [covariance_spin] at l2
  filter_upwards [Metric.tendsto_nhds.mp l1 (ε / 4) (by positivity),
    Metric.tendsto_nhds.mp l3 (ε / 4) (by positivity), l2.eventually (gt_mem_nhds h1),
    (hS.tendsto_pair ha hv hv).eventually (eventually_le_nhds (lt_add_one _))] with r h2 h3 h4 h5
  have e1 : ∫ σ, plain ν (E v r) σ * E (spin g) r σ ∂ν.toMeasure =
      (∫ σ, plain ν (E v r) σ * E (spin g₁) r σ ∂ν.toMeasure) +
        ((∫ σ, plain ν (E v r) σ * E (spin g₂) r σ ∂ν.toMeasure) +
          ∫ σ, plain ν (E v r) σ * E (spin g₃) r σ ∂ν.toMeasure) := by
    have i23 : Integrable (fun σ => plain ν (E v r) σ * E (spin g₂) r σ +
        plain ν (E v r) σ * E (spin g₃) r σ) ν.toMeasure := (hi _ r).add (hi _ r)
    rw [← integral_add (hi (spin g₂) r) (hi (spin g₃) r), ← integral_add (hi (spin g₁) r) i23]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h6 : E (spin g) r σ = E (spin g₁) r σ + (E (spin g₂) r σ + E (spin g₃) r σ) := by
      have h7 : spin g = spin g₁ + (spin g₂ + spin g₃) := by rw [← map_add, ← map_add, ← hsum]
      change jointField β T z y r (spin g) σ = _
      rw [h7, joint_add, joint_add]
    change plain ν (E v r) σ * E (spin g) r σ = _
    rw [h6]
    ring
  have e2 : |∫ σ, plain ν (E v r) σ * E (spin g₂) r σ ∂ν.toMeasure| ≤ ε / 4 := by
    refine (abs_integral_mul_le_sqrt (hm v r) (hE (spin g₂) r).measurable (hb v r)
      ((exists_bound (hE (spin g₂) r)).imp fun c h => h.2)).trans ?_
    have h6 : ∫ σ, plain ν (E v r) σ ^ 2 ∂ν.toMeasure ≤ A := by
      refine (plain_sq_le (hE v r)).trans ?_
      simp only [sq]
      exact h5
    have h7 : ∫ σ, E (spin g₂) r σ ^ 2 ∂ν.toMeasure ≤ (ε / 4) ^ 2 / A := by
      simp only [sq (E _ _ _)]
      exact h4.le
    refine (mul_le_mul (Real.sqrt_le_sqrt h6) (Real.sqrt_le_sqrt h7) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_mul hA.le, mul_div_cancel₀ _ hA.ne', Real.sqrt_sq (by positivity)]
  change dist (∫ σ, plain ν (E v r) σ * E (spin g) r σ ∂ν.toMeasure) 0 < ε
  rw [Real.dist_eq, sub_zero] at h2 h3 ⊢
  rw [e1]
  have t1 := abs_lt.mp h2
  have t2 := abs_le.mp e2
  have t3 := abs_lt.mp h3
  refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
