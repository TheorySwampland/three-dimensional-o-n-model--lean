module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Boundary

/-! A property which holds somewhere on every sequence with vanishing one-step
loss holds at all late scales with a small loss, large-charge/exponent.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem of_flat (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) {P : ℕ → Prop}
    (hP : ∀ m : ℕ → ℕ, StrictMono m → Tendsto (fun n => loss (fun x => (h.point x).1) (m n + 1) -
      loss (fun x => (h.point x).1) (m n)) atTop (𝓝 0) → ∃ n, P (m n)) :
    ∃ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      loss (fun x => (h.point x).1) (n+1) - loss (fun x => (h.point x).1) n < δ → P n := by
  obtain ⟨hi,h₀,hX⟩ := boundary_input hN h
  by_contra! hne
  have hb (k : ℕ) : ∃ᶠ n in atTop, ¬ P n ∧ loss (fun x => (h.point x).1) (n+1) -
      loss (fun x => (h.point x).1) n < 1 / ((k:ℝ)+1) := by
    refine frequently_atTop.mpr fun n₀ => ?_
    obtain ⟨n,hn,hl,hr⟩ := hne (1/((k:ℝ)+1)) (by positivity) n₀
    exact ⟨n,hn,hr,hl⟩
  obtain ⟨m,hm,hm'⟩ := extraction_forall_of_frequently hb
  obtain ⟨n,hn⟩ := hP m hm (by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K,hK⟩ := exists_nat_one_div_lt hε
    obtain ⟨J,hJ⟩ := eventually_atTop.mp
      (hm.tendsto_atTop.eventually (drift hi h₀ hX (half_pos hε)))
    refine ⟨max K J,fun k hk => ?_⟩
    have h1 := hJ k ((le_max_right _ _).trans hk)
    have h2 := (hm' k).2
    have h3 : 1 / ((k:ℝ)+1) ≤ 1 / ((K:ℝ)+1) := by
      have : (K:ℝ) ≤ k := Nat.cast_le.mpr ((le_max_left _ _).trans hk)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith)
  exact (hm' n).1 hn

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
