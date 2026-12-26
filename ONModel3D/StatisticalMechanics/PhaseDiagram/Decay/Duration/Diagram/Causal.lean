module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Polynomial

/-! The right half-plane estimate for products of linear factors in a boundary state.
The lower bound on the tori is independent of the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Filter MeasureTheory Selector.Circle
open StatisticalMechanics.LeeYang (Axis signal)
open LayerBridge.Capacity (exchange continuous_exchange)
open scoped Topology

variable {N : ℕ+} {i : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A linear factor, with its position, direction and coefficient. -/
abbrev Tag (N : ℕ+) := Site × (Fin N → ℝ) × ℂ

def factor (i : Fin N) (p : Tag N) (σ : SpinConfiguration N) : ℂ :=
  1 + p.2.2 * look (null i p.2.1) p.1 σ

def factors (i : Fin N) (l : List (Tag N)) (σ : SpinConfiguration N) : ℂ :=
  (l.map fun p => factor i p σ).prod

theorem continuous_factors (i : Fin N) (l : List (Tag N)) : Continuous (factors i l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    exact (continuous_const.add (continuous_const.mul (continuous_look _ _))).mul ih

def Allowed (i : Fin N) (p : Tag N) : Prop :=
  0 < p.2.2.re ∧ ∑ a ∈ Finset.univ.erase i, p.2.1 a ^ 2 ≤ 1

theorem factors_bound (h : Threshold.BoundaryState β ν) (k : ℕ)
    {l : List (Tag N)} (hl : ∀ p ∈ l, Allowed i p) :
    (l.map fun p => p.2.2.re / ‖p.2.2‖).prod ≤ ‖turn β k (factors i l)‖ := by
  let φ (p : Tag N) : ℂ × (Axis (DyadicTorus k) N → ℝ) :=
    (Complex.I * p.2.2, toward i p.2.1 (dyadicProjection k p.1))
  have h1 (σ : DyadicTorus k → Spin N) :
      Graph.Source.reading i (l.map φ) σ = factors i l (extendPeriod (dyadicProjection k) σ) := by
    rw [Graph.Source.reading, factors, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply, φ, signal_toward, factor]
    change 1 + Complex.I * p.2.2 * (-Complex.I * look (null i p.2.1)
      (dyadicProjection k p.1) σ) = 1 + p.2.2 * look (null i p.2.1) (dyadicProjection k p.1) σ
    linear_combination -(p.2.2 * look (null i p.2.1) (dyadicProjection k p.1) σ) * Complex.I_sq
  have h2 := Graph.Source.reading_causal
    (Product.admits_exchange i Prod.fst (torusTarget (dyadicProjection k)) (strength h k))
    (l := l.map φ) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ⟨by simpa only [φ, Complex.I_mul_im] using (hl _ hp).1,
        toward_causal (hl p hp).2 _⟩
  have hZ := LeeYang.partition_pos (continuous_exchange (u := Prod.fst)
    (v := torusTarget (dyadicProjection k)) (J := fun _ => β) N)
  rw [turn, Graph.Source.average, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hZ.le, le_div_iff₀ hZ]
  simpa only [List.map_map, Function.comp_def, φ, Complex.I_mul_im, norm_mul, Complex.norm_I,
    one_mul, h1] using h2

theorem factors_ne_zero (h : Threshold.BoundaryState β ν)
    {l : List (Tag N)} (hl : ∀ p ∈ l, Allowed i p) :
    ∫ σ, factors i l σ ∂ν.toMeasure ≠ 0 := by
  have hp : 0 < (l.map fun p => p.2.2.re / ‖p.2.2‖).prod := by
    refine List.prod_pos fun v hv => ?_
    obtain ⟨p, hpl, rfl⟩ := List.mem_map.mp hv
    have h1 := (hl p hpl).1
    exact div_pos h1 (norm_pos_iff.mpr fun e => by simp [e] at h1)
  exact norm_pos_iff.mp (hp.trans_le (ge_of_tendsto'
    (tendsto_turn h (continuous_factors i l)).norm fun k => factors_bound h k hl))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
