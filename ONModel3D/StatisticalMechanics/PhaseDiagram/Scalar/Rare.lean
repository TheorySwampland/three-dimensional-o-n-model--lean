module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Overlap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Bad
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Plus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Four
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Pass the two-spin event to the plus state, then take a common finite
volume threshold for the candidate boxes. See continuity/scalar-variance/finite.md,
lines 59–71. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Topology

variable {β : ℝ}

def mismatch (ν : State) (U : Finset Site) : ℝ :=
  (ν.toMeasure.prod ν.toMeasure).real {p | (∑ x ∈ U, (p.1 x).val 0 * (p.2 x).val 0) ≤ 0}

theorem mismatch_clopen (U : Finset Site) :
    IsClopen {p : Spins × Spins | (∑ x ∈ U, (p.1 x).val 0 * (p.2 x).val 0) ≤ 0} := by
  have : Finite (Spin 1) := Finite.of_equiv Bool QFTModel.ONModel3D.Ising.spinEquiv
  let f (p : Spins × Spins) : Pattern 1 U × Pattern 1 U :=
    (fun x => p.1 x.val, fun x => p.2 x.val)
  have hf : Continuous f := by unfold f; fun_prop
  let E := {p : Pattern 1 U × Pattern 1 U | (∑ x, (p.1 x).val 0 * (p.2 x).val 0) ≤ 0}
  have he : {p : Spins × Spins | (∑ x ∈ U, (p.1 x).val 0 * (p.2 x).val 0) ≤ 0} = f ⁻¹' E := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, f]
    rw [← Finset.sum_coe_sort U]
  rw [he]
  exact (isClopen_discrete E).preimage hf

theorem tendsto_mismatch (hb : 0 ≤ β) (U : Finset Site) :
    Tendsto (fun l => mismatch (Ising.plusLaw β l) U) atTop (𝓝 (mismatch (plus β) U)) := by
  have ht : Tendsto (fun l => (Ising.plusLaw β l).prod (Ising.plusLaw β l))
      atTop (𝓝 ((plus β).prod (plus β))) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      ((tendsto_plus hb).prodMk_nhds (tendsto_plus hb))
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht
    (E := {p : Spins × Spins | (∑ x ∈ U, (p.1 x).val 0 * (p.2 x).val 0) ≤ 0})
    (by rw [isClopen_iff_frontier_eq_empty.mp (mismatch_clopen U), measure_empty])
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

theorem rare (hb : 0 < β) (hm : magnetization (plus β) 0 ≠ 0) :
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀, ∀ {Ω : ℕ → Type*} [∀ l, MeasurableSpace (Ω l)]
      (μ : ∀ l, Measure (Ω l)) (K : ∀ l, Ω l → Set Site),
      (∀ U : Finset Site, U.Nonempty → ∀ᶠ l in atTop,
        (μ l).real {ω | Disjoint (K l ω) (U : Set Site)} ≤ 2 * mismatch (Ising.plusLaw β l) U) →
      ∀ {k : ℕ} {A : Finset (Finset Site)}, 0 < k → A.card ≤ spreadCount^k →
      (∀ C ∈ A, C.card = k ∧ Separated r C ∧ ∀ S ⊆ C, ∀ u ∈ cells r S,
        (∑ v ∈ cells r S, (1 + dist u v)⁻¹) ≤ spreadEnergy * (r:ℝ)^2) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ l in atTop, (μ l).real (bad r k A (K l)) ≤
        2 * Real.exp (-(k:ℝ)) + δ := by
  obtain ⟨c, hc, hbound⟩ := overlap hb (plus_ergodic hb.le) hm
  obtain ⟨r₀, h₀, hr⟩ := bad_le hc
  refine ⟨r₀, h₀, ?_⟩
  intro r hl Ω _ μ K h k A hk hcard hgood δ hδ
  let M := (2 * (spreadCount:ℝ))^k
  have hM : 0 < M := by
    have := spreadCount_pos
    unfold M
    positivity
  have hε := div_pos hδ hM
  have hU (U : Finset Site) (hu : U.Nonempty) : ∀ᶠ l in atTop,
      (μ l).real {ω | Disjoint (K l ω) (U : Set Site)} ≤
        2 * Real.exp (-c * (U.card:ℝ)^2 / (∑ v ∈ U, ∑ w ∈ U, (1+dist v w)⁻¹)) + δ/M := by
    have ht := (tendsto_mismatch hb.le U).const_mul 2
    filter_upwards [h U hu, ht.eventually_le_const (lt_add_of_pos_right _ hε)] with l hi hj
    exact hi.trans (hj.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hbound U hu) zero_le_two) _))
  have hfamily : ∀ᶠ l in atTop, ∀ C ∈ A, ∀ S ∈ C.powerset.filter (fun S => k ≤ 2*S.card),
      let U := cells r S
      (μ l).real {ω | Disjoint (K l ω) (U : Set Site)} ≤
        2 * Real.exp (-c * (U.card:ℝ)^2 / (∑ v ∈ U, ∑ w ∈ U, (1+dist v w)⁻¹)) + δ/M := by
    refine (eventually_all_finset _).mpr fun C hC =>
      (eventually_all_finset _).mpr fun S hS => hU (cells r S) ?_
    obtain ⟨hs,hk'⟩ := Finset.mem_filter.mp hS
    have hs' := half_cells_le (hgood C hC).2.1 (Finset.mem_powerset.mp hs) hk'
    exact Finset.card_pos.mp ((Nat.mul_pos hk (pow_pos (h₀.trans_le hl) 3)).trans_le hs')
  filter_upwards [hfamily] with l hi
  refine (hr r hl (μ l) (K l) hε.le hk hcard hgood
    (fun C hC S hs hm => hi C hC S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hm⟩))).trans_eq ?_
  exact congrArg (2 * Real.exp (-(k:ℝ)) + ·) (mul_div_cancel₀ _ hM.ne')

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
end
