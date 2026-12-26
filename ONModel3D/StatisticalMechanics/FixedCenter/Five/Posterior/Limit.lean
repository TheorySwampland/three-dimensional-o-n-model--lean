module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Dual
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Stability of order and cyclic monotonicity for `centerstep/heat.md`.
Open neighborhoods of finitely many points of the limiting support must
simultaneously meet every sufficiently late support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Filter Transport Metric
open scoped Topology

variable {A : Type*} [MetricSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {π : ℕ → ProbabilityMeasure (A × A)} {ρ : ProbabilityMeasure (A × A)}

/-- Order is a closed condition on pairs and therefore survives weak convergence. -/
theorem ordered_limit [Preorder A] [OrderClosedTopology A]
    (h : Tendsto π atTop (𝓝 ρ)) (ho : ∀ n, ∀ᵐ z ∂(π n : Measure (A × A)), z.2 ≤ z.1) :
    ∀ᵐ z ∂(ρ : Measure (A × A)), z.2 ≤ z.1 := by
  let G := {z : A × A | z.2 ≤ z.1}ᶜ
  have hg : IsOpen G := (isClosed_le continuous_snd continuous_fst).isOpen_compl
  have hz (n : ℕ) : (π n : Measure (A × A)) G = 0 := ho n
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hg
  simp only [hz, liminf_const] at hl
  exact le_bot_iff.mp hl

private theorem eventually_hit (h : Tendsto π atTop (𝓝 ρ)) {z : A × A}
    (hz : z ∈ (ρ : Measure (A × A)).support) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ y ∈ ball z r, y ∈ (π n : Measure (A × A)).support := by
  have hpos := (Measure.mem_support_iff_forall _).mp hz _ (ball_mem_nhds _ hr)
  have hlt := hpos.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h isOpen_ball)
  filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hn.ne' (ae_restrict_of_ae Measure.support_mem_ae)

/-- Cyclic monotonicity for a continuous cost also survives weak convergence. -/
theorem cyclic_limit {C : A × A → ℝ} (hC : Continuous C) (h : Tendsto π atTop (𝓝 ρ))
    (hc : ∀ n, Cyclic C (π n : Measure (A × A)).support) :
    Cyclic C (ρ : Measure (A × A)).support := by
  intro m z hz σ
  by_contra! hlt
  let U := {x : Fin m → A × A | (∑ i, C ((x (σ i)).1, (x i).2)) < ∑ i, C (x i)}
  have ho : IsOpen U := isOpen_lt
    (continuous_finsetSum _ fun i _ =>
      hC.comp ((continuous_apply (σ i)).fst.prodMk (continuous_apply i).snd))
    (continuous_finsetSum _ fun i _ => hC.comp (continuous_apply i))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (show z ∈ U from hlt))
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i => eventually_hit h (hz i) hr).exists
  choose y hy hys using hn
  have hin : y ∈ ball z r := mem_ball.mpr ((dist_pi_lt_iff hr).mpr fun i => mem_ball.mp (hy i))
  exact (hc n m y hys σ).not_gt (hr' hin)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
