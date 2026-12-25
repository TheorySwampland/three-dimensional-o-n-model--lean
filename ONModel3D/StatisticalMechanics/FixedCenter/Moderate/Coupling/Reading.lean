module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Weight
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope

/-! Integrals against the exchange weight in terms of the shares of the first plane,
critical-state/work/moderate.md, section seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open scoped unitInterval

variable {N : ℕ+} {a b c d : Fin N} {V E : Type} [Fintype V] [Fintype E]

/-- The average over the shares at fixed spins. -/
def shareMean (a b c d : Fin N) (u v : E → V) (J : E → ℝ)
    (r : (V → Spin N) → (V → I) → ℝ) (η : V → Spin N) : ℝ :=
  ∫ s, shareWeight u v J a b c d η s * r η s

variable {u v : E → V} {J : E → ℝ}

/-- An integral of a function which does not read the phases. -/
theorem integral_reading (h : Distinct a b c d) {R : (V → Spin N) → ℝ} (hR : Continuous R)
    {r : (V → Spin N) → (V → I) → ℝ} (hr : ∀ η s z, R (mix h (η,s,z)) = r η s) :
    ∫ η, R η * Real.exp (exchange u v J η) ∂prior V N =
      ∫ η, shareMean a b c d u v J r η ∂prior V N := by
  have hc : Continuous fun η => R η * Real.exp (exchange u v J η) :=
    hR.mul (LayerBridge.Capacity.continuous_exchange u v J N).rexp
  rw [integral_mix h hc]
  simp only [hr, integral_const_mul, integral_exchange_mix u v J h, shareMean]
  simp only [mul_comm (r _ _)]

theorem integrable_reading (h : Distinct a b c d) {r : (V → Spin N) → (V → I) → ℝ}
    (hr : Continuous fun p : (V → Spin N) × (V → I) => r p.1 p.2) :
    Integrable (shareMean a b c d u v J r) (prior V N) := by
  have hc : Continuous (Function.uncurry fun (η : V → Spin N) (s : V → I) =>
      shareWeight u v J a b c d η s * r η s) := (continuous_shareWeight h).mul hr
  have h1 : Continuous fun η => ∫ s, shareWeight u v J a b c d η s * r η s := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := volume) hc isCompact_univ
  exact h1.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [Fintype V] in
theorem first_mem (h : Distinct a b c d) (η : V → Spin N) (s : V → I) :
    first a b c d η s ∈ Set.Icc (0 : V → ℝ) 1 :=
  ⟨fun i => mul_nonneg (both_nonneg _) (s i).property.1, fun i =>
    (mul_le_of_le_one_right (both_nonneg _) (s i).property.2).trans (both_le_one h _)⟩

omit [Fintype V] in
theorem continuous_planar_field (i j : Fin N) :
    Continuous fun (η : V → Spin N) (k : V) => planar i j (η k) := by
  refine continuous_pi fun k => ?_
  have hs (l : Fin N) : Continuous fun η : V → Spin N => (η k).val l :=
    (EuclideanSpace.proj l).continuous.comp (continuous_subtypeVal.comp (continuous_apply k))
  exact ((hs i).pow 2).add ((hs j).pow 2)

omit [Fintype V] in
theorem continuous_first :
    Continuous fun p : (V → Spin N) × (V → I) => first a b c d p.1 p.2 := by
  refine continuous_pi fun i => ?_
  have h1 := ((continuous_apply i).comp (continuous_planar_field (V := V) a b)).comp
    (continuous_fst (X := V → Spin N) (Y := V → I))
  have h2 := ((continuous_apply i).comp (continuous_planar_field (V := V) c d)).comp
    (continuous_fst (X := V → Spin N) (Y := V → I))
  exact (h1.add h2).mul (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))

omit [Fintype V] in
theorem planar_field_mem (h : Distinct a b c d) (η : V → Spin N) :
    (fun k => planar a b (η k)) ∈ Set.Icc (0 : V → ℝ) 1 := by
  refine ⟨fun k => add_nonneg (sq_nonneg _) (sq_nonneg _), fun k => ?_⟩
  have h1 := both_le_one h (η k)
  have h2 : 0 ≤ planar c d (η k) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold both at h1
  change planar a b (η k) ≤ 1
  linarith

omit [Fintype V] in
theorem planar_field_mix (h : Distinct a b c d) (η : V → Spin N) (s : V → I)
    (z : (V → Circle) × (V → Circle)) :
    (fun k => planar a b (mix h (η,s,z) k)) = first a b c d η s :=
  funext fun _ => planar_share_first h _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
