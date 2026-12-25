module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Fit

/-! Continuity and positivity of the magnetic potentials imply uniform flatness on
the shrinking tubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

variable {k g₀ D b : ℕ} {f : Space → ℝ} {U : Finset Cell} {ω : ℕ → ℝ}

theorem flat (hf : Continuous f) (hp : ∀ y, 0 < f y) (hω : ∀ h, 0 < ω h) (hU : U ⊆ half D b g₀)
    (k : ℕ) : ∀ᶠ t in refineLimit, ∀ x ∈ t.cells k g₀ U, ∀ y ∈ room t.g x,
      Flat (ω t.h) t.g (t.level k) x (fun u => ENNReal.ofReal (f u)) y := by
  let B := Metric.closedBall (0 : Space) (3 * D)
  have hc : IsCompact B := isCompact_closedBall _ _
  have h0 : (0 : Space) ∈ B := Metric.mem_closedBall_self (by positivity)
  obtain ⟨v, _, hv⟩ := hc.exists_isMinOn ⟨0, h0⟩ hf.continuousOn
  choose δ hδ hu using fun h => Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf.continuousOn) _ (mul_pos (hp v) (hω h))
  have hδ' : ∀ᶠ t in refineLimit, 3 * length t.a < δ t.h := by
    have h1 : Tendsto (fun a => 3 * length a) atTop (𝓝 0) := by
      simpa [length, side] using tendsto_side.const_mul 3
    exact eventually_refine.mpr (.of_forall fun h => (h1.eventually_lt_const (hδ h)).mono
      fun _ ht => .of_forall fun _ => ht)
  filter_upwards [tendsto_first.eventually (eventually_ge_atTop g₀), fine k, hδ']
    with t ht hg hd x hx y hy
  have h1 : g₀ ≤ t.g := ht.trans ((t.le_last k).trans (by omega))
  obtain ⟨p, hp', hxp⟩ := mem_biUnion.mp (t.cells_sub _ _ _ hx)
  have hpc := (mem_filter.mp (hU hp')).1
  have h2 : y ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact room_norm (parts_cube h1 hpc hxp) hy
  refine ⟨(ENNReal.ofReal_pos.mpr (hp y)).ne', fun i u h3 => ?_⟩
  have h4 : 2 * t.level k i ≤ t.g := by have := (t.interval i).2; omega
  obtain ⟨x', hx', hux'⟩ := exists_room h4 h3
  have h5 : u ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact room_norm (parts_cube h1 hpc (tube_subset_parts (ht.trans (t.interval i).1) hxp hx')) hux'
  have h6 : length (t.level k i) ≤ length t.a :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (t.interval i).1
  have h7 := stick_dist (room_stick h4 self_mem_tube hy) h3
  have h8 := hu t.h y h2 u h5 (by linarith)
  rw [Real.dist_eq] at h8
  have h9 := h8.le.trans (mul_le_mul_of_nonneg_right (hv h2) (hω t.h).le)
  rw [← ENNReal.ofReal_mul (hp y).le, ← ENNReal.ofReal_mul (hp y).le]
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp h9).2]),
    ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp h9).1])⟩

/-- The scales and mesh required for the uniform estimate of the chains. -/
theorem eventually_crossings {V : Type} [Fintype V] (s : V → Fin k) (r : V) {f' : Space → ℝ}
    (hf : Continuous f) (hf' : Continuous f') (hp : ∀ y, 0 < f y) (hp' : ∀ y, 0 < f' y)
    {M : ℝ} (hM : ∀ y, f y ≤ M ∧ f' y ≤ M) (hU : U ⊆ half D b g₀) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    let F := fun y => ENNReal.ofReal (f y)
    let F' := fun y => ENNReal.ofReal (f' y)
    ∀ᶠ t in refineLimit, ∀ x ∈ t.cells k g₀ U,
      crossings t.g (t.level k) s r x F F' ≤
        (Mass.sided s (univ.erase r) + ε) * passage t.g F F' [x] ∧
      Mass.sided s (univ.erase r) * passage t.g F F' [x] ≤ crossings t.g (t.level k) s r x F F' +
        ε * passage t.g F F' [x] + ε * volume (room t.g x) := by
  intro F F'
  have h1 (h : ℕ) := crossings_near h s r hε
  choose a₀ _ ω₀ hw _ h2 using h1
  have h3 : ∀ᶠ t in refineLimit, a₀ t.h ≤ t.a :=
    eventually_refine.mpr (.of_forall fun h =>
      (eventually_ge_atTop (a₀ h)).mono fun _ ha => .of_forall fun _ => ha)
  have h4 : ∀ᶠ t in refineLimit, ∀ x ∈ t.cells k g₀ U, ∀ y ∈ room t.g x,
      Flat (ω₀ t.h) t.g (t.level k) x F y ∧ Flat (ω₀ t.h) t.g (t.level k) x F' y := by
    filter_upwards [flat hf hp hw hU k, flat hf' hp' hw hU k] with t h4 h5 x hx y hy
    exact ⟨h4 x hx y hy, h5 x hx y hy⟩
  have h5 := (spaced k).and h3
  rw [eventually_refine] at h5
  refine ((fine k).and h4).mp ?_
  refine eventually_refine.mpr (h5.mono fun h hh => hh.mono fun a ha => ?_)
  obtain ⟨g₀', hsp, ha₀⟩ := ha.exists
  have h6 := h2 h (Run.level (h, a, g₀') k) (fun i => ha₀.trans (Run.interval _ i).1)
    hsp (ENNReal.ofReal M) (ENNReal.ofReal M) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  filter_upwards [h6] with g hg ht x hx
  exact hg x F F' hf.measurable.ennreal_ofReal hf'.measurable.ennreal_ofReal
    (fun y => ENNReal.ofReal_le_ofReal (hM y).1) (fun y => ENNReal.ofReal_le_ofReal (hM y).2)
    fun y hy => ⟨Run.deep ht.1 hx y hy, ht.2 x hx y hy⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
