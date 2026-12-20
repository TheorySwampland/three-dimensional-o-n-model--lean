module

public import ONModel3D.StatisticalMechanics.Directional.Reading

/-! The continuous posterior density on a window and its action on local
tests. See ising-ii/random.md, lines 112–114. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β) {U S : Finset Site}

theorem reading_depends (hS : S ⊆ U) (z : M.Record) (b : Boundary N) :
    DependsOn (M.reading U S z b) (S : Set Site) := by
  intro σ τ h
  rw [reading, reading, M.normal_eq U z b σ τ]
  refine congrArg (· / M.normal U z b τ) (integral_congr_ae (ae_of_all _ fun η => ?_))
  refine M.factor_depends U z b fun i hi => ?_
  have hu : i ∈ S ∪ (U \ S) := by
    rw [Finset.union_sdiff_of_subset hS]
    exact hi
  rcases Finset.mem_union.mp hu with hs | hs
  · have hn : i ∉ U \ S := Finset.notMem_sdiff_of_mem_right hs
    simp only [fillRegion, dite_eq_right hn, h i hs]
  · simp only [fillRegion, dite_eq_left hs]

theorem reading_continuous (U S : Finset Site) (z : M.Record) :
    Continuous (Function.uncurry (M.reading U S z)) := by
  have hc : Continuous (fun p : (Boundary N × SpinConfiguration N) × SpinConfiguration N =>
      (p.1.1, p.2)) := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hn : Continuous (fun p : Boundary N × SpinConfiguration N =>
      prior (U \ S) p.2 (M.factor U z p.1)) := by
    refine continuous_prior (U \ S) (σ := Prod.snd) continuous_snd
      (F := fun p : Boundary N × SpinConfiguration N => M.factor U z p.1) ?_
    change Continuous (fun p : (Boundary N × SpinConfiguration N) × SpinConfiguration N =>
      M.factor U z p.1.1 p.2)
    simpa only [Function.uncurry] using (M.factor_joint U z).comp' hc
  exact hn.div (M.continuous_normal U z) fun p => (M.normal_pos U z p.1 p.2).ne'

theorem mean_reading (hS : S ⊆ U) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) (hd : DependsOn F (S : Set Site)) :
    M.mean U z b σ F = prior S σ (fun τ => M.reading U S z b τ * F τ) := by
  have hdis : Disjoint S (U \ S) := Finset.disjoint_left.mpr fun _ hs =>
    Finset.notMem_sdiff_of_mem_right hs
  have hu := prior_union hdis σ (F := fun τ => M.factor U z b τ * F τ)
    ((M.factor_continuous U z b).mul hf)
  rw [Finset.union_sdiff_of_subset hS] at hu
  rw [mean, hu, prior, ← integral_div, prior]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [reading, M.normal_eq U z b (fillRegion S σ η) σ, div_mul_eq_mul_div]
  refine congrArg (· / M.normal U z b σ) ?_
  rw [prior, prior, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  refine congrArg (M.factor U z b _ * ·) (hd fun i hi => ?_)
  have hn : i ∉ U \ S := Finset.notMem_sdiff_of_mem_right hi
  simp only [fillRegion, dite_eq_right hn]

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
