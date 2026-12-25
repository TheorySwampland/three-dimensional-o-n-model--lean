module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Seen
import Mathlib.Tactic

/-! The passage through the volume limit at a fixed root and a fixed finite
set, plateau/hit.md (3). A continuous version of each prediction suffices.
We retain the joint convergence needed to test their directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site} {ι : Type} {f : ι → Spin N → ℝ}

/-- A continuous version of the prediction of `F` from the spins of `B`. -/
structure Projects (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Finset Site)
    (F G : SpinConfiguration N → ℝ) : Prop where
  continuous : Continuous G
  depends : DependsOn G (B : Set Site)
  pairing : ∀ ψ : SpinConfiguration N → ℝ, Continuous ψ → DependsOn ψ (B : Set Site) →
    ∫ σ, ψ σ * G σ ∂ν.toMeasure = ∫ σ, ψ σ * F σ ∂ν.toMeasure

theorem limit_projects {f : Spin N → ℝ} (h : Threshold.BoundaryState β ν) (hf : Continuous f)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) {g : ({x // x ∈ B} → Spin N) →ᵇ ℝ}
    (hg : Tendsto (fun n => seen β (dyadicProjection (ns n)) B y hf) atTop (𝓝 g)) :
    Projects ν B (fun σ => f (σ y)) (fun σ => g (lookOn B σ)) := by
  refine ⟨g.continuous.comp (continuous_lookOn B), fun σ τ he =>
    congrArg g (funext fun x => he x.val x.property), fun ψ hψ hB => ?_⟩
  let P : ({x // x ∈ B} → Spin N) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun ζ => ψ (Far.Domination.fillOn B ζ),
      hψ.comp (Far.Domination.continuous_fillOn B)⟩
  have hP (σ : SpinConfiguration N) : P (lookOn B σ) = ψ σ :=
    hB fun _ hx => Far.Domination.fillOn_look σ (Finset.mem_coe.mp hx)
  have ht := (Duration.tendsto_state h).comp hns
  have h1 := tendsto_reading ht (continuous_lookOn B) (tendsto_const_nhds.mul hg :
    Tendsto (fun n => P * seen β (dyadicProjection (ns n)) B y hf) atTop (𝓝 (P * g)))
  simp only [FunLike.coe_mul, Pi.mul_apply, hP] at h1
  have hc : Continuous fun σ : SpinConfiguration N => ψ σ * f (σ y) :=
    hψ.mul (hf.comp (continuous_apply y))
  refine tendsto_nhds_unique h1 ((tendsto_mean ht hc).congr' ?_)
  filter_upwards [hns.eventually (eventually_injOn_dyadic B)] with n hn
  exact (integral_seen hf hn hψ hB).symm

theorem eventually_off (hy : y ∉ B) :
    ∀ᶠ k in atTop, dyadicProjection k y ∉ B.image (dyadicProjection k) := by
  filter_upwards [eventually_injOn_dyadic (insert y B)] with k hk he
  obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp he
  exact hy (hk (Finset.mem_insert_of_mem hz) (Finset.mem_insert_self _ _) hz' ▸ hz)

/-- Simultaneous passage through the volume limit for continuous functions of the
predictions of a finite family. -/
theorem exists_predictions [Fintype ι] (h : Threshold.BoundaryState β ν) (hy : y ∉ B)
    (hf : ∀ i, Continuous (f i)) (h1 : ∀ i u, |f i u| ≤ 1) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ (φ : ℕ → ℕ) (g : SpinConfiguration N → ι → ℝ), StrictMono φ ∧
      (∀ i, Projects ν B (fun σ => f i (σ y)) (fun σ => g σ i)) ∧
        ∀ F : (ι → ℝ) → ℝ, Continuous F →
          Tendsto (fun n => ∫ σ, F (fun i =>
            seen β (dyadicProjection (ns (φ n))) B y (hf i) (lookOn B σ))
              ∂(torusState N β (dyadicProjection (ns (φ n)))).toMeasure) atTop
                (𝓝 (∫ σ, F (g σ) ∂ν.toMeasure)) := by
  let m (k : ℕ) (i : ι) : ({x // x ∈ B} → Spin N) →ᵇ ℝ :=
    if dyadicProjection k y ∉ B.image (dyadicProjection k) then seen β (dyadicProjection k) B y (hf i)
      else 0
  have hm (k i ζ) : |m k i ζ| ≤ 1 := by
    by_cases hk : dyadicProjection k y ∉ B.image (dyadicProjection k)
    · simp only [m, ite_eq_left hk]
      exact abs_seen_le (hf i) (h1 i) _
    · simp only [m, ite_eq_right hk]
      simp
  have hv : Tendsto (variation β B) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (variation β B) := by unfold variation; fun_prop
    simpa [variation] using hc.tendsto 0
  have he (k i ζ ζ') : |m k i ζ - m k i ζ'| ≤ variation β B (dist ζ ζ') := by
    by_cases hk : dyadicProjection k y ∉ B.image (dyadicProjection k)
    · simp only [m, ite_eq_left hk]
      exact abs_seen_sub_le h.pos.le hk (hf i) (h1 i) _ _
    · simp only [m, ite_eq_right hk, FunLike.coe_zero, Pi.zero_apply, sub_self, abs_zero]
      have := h.pos
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  obtain ⟨g, φ, hφ, hg⟩ := exists_limit hm hv he ns
  have hn : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hg' : Tendsto (fun n i => seen β (dyadicProjection (ns (φ n))) B y (hf i))
      atTop (𝓝 g) := by
    refine hg.congr' ?_
    filter_upwards [hn.eventually (eventually_off hy)] with n hn'
    exact funext fun i => ite_eq_left hn'
  refine ⟨φ, fun σ i => g i (lookOn B σ), hφ, fun i =>
    limit_projects h (hf i) hn (tendsto_pi_nhds.mp hg' i), fun F hF => ?_⟩
  exact tendsto_reading ((Duration.tendsto_state h).comp hn) (continuous_lookOn B)
    (tendsto_test hF hg')

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
