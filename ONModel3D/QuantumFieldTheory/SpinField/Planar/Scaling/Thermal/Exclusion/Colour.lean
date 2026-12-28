module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Placement

/-! The colour comparison in `xy-cft/flux/fourth.md` (3) is made with
the positions held fixed. Summing over both placements gives the factor
`b^8` and the two original magnetic windows in `flux/weaken.md`. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Colour

open MeasureTheory
open scoped ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {spin : Ω → SpinConfiguration 2}
  {P : ProbabilityMeasure Ω} {c : Ω → Cluster} {t b : ℝ} {n : ℕ}

/-- Fixed-pair comparison with the two positive window normalizations
included on both sides. -/
structure Bound (spin : Ω → SpinConfiguration 2) (P : ProbabilityMeasure Ω)
    (c : Ω → Cluster) (t : ℝ) (n : ℕ) : Prop where
  measurable : ∀ (p : Placement t n) (q : Placement 1 n),
    MeasurableSet {ω | Linked (c ω) p q}
  compare : ∀ (p : Placement t n) (q : Placement 1 n),
    (∫ ω, contribution (c ω) p q (spin ω) ∂P.toMeasure) ≤
      (∫ ω, word p (spin ω) * conj (word q (spin ω)) ∂P.toMeasure).re / 16

private theorem integrable_contribution (h : Bound spin P c t n)
    (hs : Measurable spin) (p : Placement t n) (q : Placement 1 n) :
    Integrable (fun ω => contribution (c ω) p q (spin ω)) P.toMeasure := by
  classical
  have hc : Continuous (fun σ => amplitude p σ * amplitude q σ) := by
    unfold amplitude leg
    fun_prop
  have hi : Integrable (fun ω => amplitude p (spin ω) * amplitude q (spin ω)) P.toMeasure :=
    (integrable_map_measure hc.aestronglyMeasurable hs.aemeasurable).mp
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  exact hi.indicator (h.measurable p q)

/-- The whole fourth-harmonic pairing is the sum of all complex words,
including coincident sites. -/
theorem pairing_eq (hs : Measurable spin) (P : ProbabilityMeasure Ω) (t : ℝ) (n : ℕ) :
    pairing spin P t n = ∑ p : Placement t n, ∑ q : Placement 1 n,
      (∫ ω, word p (spin ω) * conj (word q (spin ω)) ∂P.toMeasure).re := by
  have hi (p : Placement t n) (q : Placement 1 n) :
      Integrable (fun ω => word p (spin ω) * conj (word q (spin ω))) P.toMeasure := by
    have hc : Continuous (fun σ => word p σ * conj (word q σ)) := by
      unfold word phase
      fun_prop
    exact (integrable_map_measure hc.aestronglyMeasurable hs.aemeasurable).mp
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  unfold pairing
  simp_rw [magnetic_pow, map_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hi p q)), Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => hi p q), Complex.re_sum]

/-- The two-cut event bound used in `Exclusion.Cut.colour`. There is no
measurability requirement on the choice of the four successful clusters. -/
theorem Bound.event (h : Bound spin P c t n) (hs : Measurable spin)
    (ht : 0 < t) (hn : 0 < n) (hb : 0 ≤ b) {A : Set Ω} (hA : MeasurableSet A)
    (ha : ∀ᵐ ω ∂P.toMeasure, ω ∈ A → Carries (c ω) t n b (spin ω)) :
    b ^ 8 * P.toMeasure.real A ≤ pairing spin P t n / 16 := by
  have hi := integrable_contribution h hs
  have hrow (p : Placement t n) := integrable_finsetSum Finset.univ (fun q _ => hi p q)
  have hsum := integrable_finsetSum Finset.univ (fun p _ => hrow p)
  calc
    _ = ∫ ω, A.indicator (fun _ => b ^ 8) ω ∂P.toMeasure := by
      rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, ∑ p : Placement t n, ∑ q : Placement 1 n,
        contribution (c ω) p q (spin ω) ∂P.toMeasure := by
      refine integral_mono_ae ((integrable_const _).indicator hA) hsum ?_
      filter_upwards [ha] with ω hω
      by_cases hx : ω ∈ A
      · rw [Set.indicator_of_mem hx]
        exact (hω hx).lower ht hn hb
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          contribution_nonneg ht hn _ _ _ _
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun p _ => hrow p), pairing_eq hs, Finset.sum_div]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [integral_finsetSum _ (fun q _ => hi p q), Finset.sum_div]
      exact Finset.sum_le_sum fun q _ => h.compare p q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Colour
