module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Limit
import Mathlib.Tactic

/-! A subsequence argument for finitely many conditional means. Uniform convergence
on the compact set of observed spins allows continuous functions of the predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {X ι : Type} [MetricSpace X] [CompactSpace X] [Fintype ι]
  {f : ℕ → ι → X →ᵇ ℝ} {g : ι → X →ᵇ ℝ}

/-- Joint compactness of a family with a common continuity modulus. -/
theorem exists_limit {K : ℝ} (hK : ∀ k i x, |f k i x| ≤ K) {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hm : ∀ k i x y, |f k i x - f k i y| ≤ ω (dist x y))
    (ns : ℕ → ℕ) : ∃ (g : ι → X →ᵇ ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => f (ns (φ n))) atTop (𝓝 g) := by
  let A (i : ι) : Set (X →ᵇ ℝ) := range fun k => f k i
  have hA (i) : IsCompact (closure (A i)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-K) K) isCompact_Icc (A i) ?_ ?_
    · rintro F x ⟨k, rfl⟩
      exact abs_le.mp (hK k i x)
    · refine Metric.equicontinuous_of_continuity_modulus ω hω _ ?_
      rintro x y ⟨F, k, rfl⟩
      rw [Real.dist_eq]
      exact hm k i x y
  obtain ⟨g, -, φ, hφ, hg⟩ := (isCompact_pi_infinite hA).tendsto_subseq
    (x := fun n => f (ns n)) fun n i => subset_closure ⟨ns n, rfl⟩
  exact ⟨g, φ, hφ, hg⟩

/-- A continuous scalar test of all entries. -/
def test {F : (ι → ℝ) → ℝ} (hF : Continuous F) (g : ι → X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => F fun i => g i x,
    hF.comp (continuous_pi fun i => (g i).continuous)⟩

omit [Fintype ι] in
theorem tendsto_test {F : (ι → ℝ) → ℝ} (hF : Continuous F) (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => test hF (f n)) atTop (𝓝 (test hF g)) := by
  have h : Continuous fun p : (ι → X →ᵇ ℝ) × X => test hF p.1 p.2 :=
    hF.comp (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).eval continuous_snd)
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  have h1 : ∀ᶠ u in 𝓝 g, ∀ x ∈ univ, dist (test hF g x) (test hF u x) < ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have h2 : Continuous fun p : (ι → X →ᵇ ℝ) × X => dist (test hF g p.2) (test hF p.1 p.2) :=
      ((test hF g).continuous.comp continuous_snd).dist h
    exact (h2.tendsto (g,x)).eventually (gt_mem_nhds (by simpa))
  exact (hf.eventually h1).mono fun n hn x => hn x (mem_univ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
