module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Taylor

/-! Limits of the dyadic fluxes on the open magnetic configuration space. The
estimate on each compact set is used only for the final smearing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

variable {n : ℕ}

/-- Pointwise convergence off the magnetic diagonals together with a bound uniform
on every compact set of distinct magnetic centers. -/
structure ShellLimit (F : ℕ → Config 2 n → ℝ) (f : Config 2 n → ℝ) : Prop where
  point : ∀ y : Config 2 n, Function.Injective y → Tendsto (fun k => F k y) atTop (𝓝 (f y))
  bound : ∀ L : Set (Config 2 n), IsCompact L → (∀ y ∈ L, Function.Injective y) →
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ y ∈ L, ‖F k y‖ ≤ C

theorem apart_at {y : Config 2 n} (hy : Function.Injective y) :
    ∀ᶠ k in atTop, Apart k y := by
  filter_upwards [apart_eventually (L := {y}) isCompact_singleton
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hy)] with k hk
  exact hk y rfl

namespace ShellLimit

variable {F H : ℕ → Config 2 n → ℝ} {f h : Config 2 n → ℝ}

theorem add (hF : ShellLimit F f) (hH : ShellLimit H h) :
    ShellLimit (fun k y => F k y + H k y) (fun y => f y + h y) := by
  refine ⟨fun y hy => (hF.point y hy).add (hH.point y hy), ?_⟩
  intro L hL hd
  obtain ⟨C, hC⟩ := hF.bound L hL hd
  obtain ⟨D, hD⟩ := hH.bound L hL hd
  refine ⟨C+D, ?_⟩
  filter_upwards [hC, hD] with k hc hd y hy
  exact (norm_add_le _ _).trans (add_le_add (hc y hy) (hd y hy))

theorem mul_left (hF : ShellLimit F f) {u : Config 2 n → ℝ} (hu : Continuous u) :
    ShellLimit (fun k y => u y * F k y) (fun y => u y * f y) := by
  refine ⟨fun y hy => (hF.point y hy).const_mul _, ?_⟩
  intro L hL hd
  obtain ⟨C, hC⟩ := hF.bound L hL hd
  obtain ⟨D, hD⟩ := hL.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨|D| * C, ?_⟩
  filter_upwards [hC] with k hc y hy
  rw [norm_mul]
  exact mul_le_mul ((hD y hy).trans (le_abs_self _)) (hc y hy) (norm_nonneg _) (abs_nonneg _)

theorem sum {ι : Type} [Fintype ι] {A : ι → ℕ → Config 2 n → ℝ} {a : ι → Config 2 n → ℝ}
    (ha : ∀ i, ShellLimit (A i) (a i)) :
    ShellLimit (fun k y => ∑ i, A i k y) (fun y => ∑ i, a i y) := by
  refine ⟨fun y hy => tendsto_finsetSum _ fun i _ => (ha i).point y hy, ?_⟩
  intro L hL hd
  choose C hC using fun i => (ha i).bound L hL hd
  refine ⟨∑ i, C i, ?_⟩
  filter_upwards [eventually_all.mpr hC] with k hk y hy
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hk i y hy)

theorem congr (hF : ShellLimit F f) (he : ∀ k y, Apart k y → F k y = H k y)
    (he' : ∀ y, Function.Injective y → f y = h y) : ShellLimit H h := by
  constructor
  · intro y hy
    rw [← he' y hy]
    exact (hF.point y hy).congr' ((apart_at hy).mono fun k hk => he k y hk)
  · intro L hL hd
    obtain ⟨C, hC⟩ := hF.bound L hL hd
    refine ⟨C, ?_⟩
    filter_upwards [hC, apart_eventually hL hd] with k hc hk y hy
    rw [← he k y (hk y hy)]
    exact hc y hy

theorem of_uniform (hu : ∀ L : Set (Config 2 n), IsCompact L →
    (∀ y ∈ L, Function.Injective y) → TendstoUniformlyOn F f atTop L)
    (hc : ∀ y, Function.Injective y → ContinuousAt f y) : ShellLimit F f := by
  constructor
  · intro y hy
    exact (hu {y} isCompact_singleton
      (by simpa only [Set.mem_singleton_iff, forall_eq] using hy)).tendsto_at rfl
  · intro L hL hd
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
      (fun y hy => (hc y (hd y hy)).continuousWithinAt)
    refine ⟨1+C, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu L hL hd) 1 one_pos] with k hk y hy
    exact (norm_le_norm_sub_add _ (f y)).trans
      (add_le_add (by rw [← dist_eq_norm, dist_comm]; exact (hk y hy).le) (hC y hy))

theorem dominated_zero (hF : ShellLimit F 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k y, Apart k y → |H k y| ≤ C * F k y) : ShellLimit H 0 := by
  constructor
  · intro y hy
    have hbound : ∀ᶠ k in atTop, ‖H k y‖ ≤ C * F k y := by
      filter_upwards [apart_at hy] with k hk
      rw [Real.norm_eq_abs]
      exact h k y hk
    have ht : Tendsto (fun k => C * F k y) atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, mul_zero] using (hF.point y hy).const_mul C
    exact squeeze_zero_norm' hbound ht
  · intro L hL hd
    obtain ⟨M, hM⟩ := hF.bound L hL hd
    refine ⟨C*M, ?_⟩
    filter_upwards [hM, apart_eventually hL hd] with k hm hk y hy
    rw [Real.norm_eq_abs]
    exact (h k y (hk y hy)).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hm y hy)) hC)

theorem of_bound_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ L : Set (Config 2 n), IsCompact L → (∀ y ∈ L, Function.Injective y) →
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ y ∈ L, |F k y| ≤ C * u k) :
    ShellLimit F 0 := by
  apply of_uniform _ (fun _ _ => continuousAt_const)
  intro L hL hd
  obtain ⟨C, hC⟩ := hb L hL hd
  have ht : Tendsto (fun k => C * u k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hu.const_mul C
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hC, ht.eventually_lt_const hε] with k hc hk y hy
  change dist (0 : ℝ) (F k y) < ε
  rw [dist_zero_left, Real.norm_eq_abs]
  exact (hc y hy).trans_lt hk

end ShellLimit

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
