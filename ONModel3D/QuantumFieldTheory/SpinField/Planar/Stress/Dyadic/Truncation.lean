module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Integrability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Linear
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Truncation along a full cubic orbit

A single indicator cutting all signed permutations simultaneously
commutes with the cubic projector. It retains the exact support,
the internal symmetry and pointwise domination by the original
observable, so every fixed-window prediction passes to the limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

/-- Cut the entire finite orbit at one level in order to preserve
the matrix-element projector. -/
def orbitSet (X : Observable) (j : ℕ) : Set (SpinConfiguration 2) :=
  {σ | ∀ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
    |X (σ ∘ signedPermutation π (direction ∘ s))| ≤ (j : ℝ)}

def orbitCut (X : Observable) (j : ℕ) : Observable := (orbitSet X j).indicator X

variable {X : Observable} {p : Part} {r j : ℕ} {σ τ : SpinConfiguration 2}

theorem orbitSet_rotate (σ : SpinConfiguration 2) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) :
    (σ ∘ signedPermutation π (direction ∘ s)) ∈ orbitSet X j ↔ σ ∈ orbitSet X j :=
  forall_signedPermutation_comp σ π s (fun τ => |X τ| ≤ (j : ℝ))

theorem abs_le_of_mem_orbitSet (h : σ ∈ orbitSet X j) : |X σ| ≤ (j : ℝ) := by
  have he : σ ∘ signedPermutation (Equiv.refl _) (direction ∘ fun _ => true) = σ := by
    funext x
    apply congrArg σ
    funext i
    simp [signedPermutation, direction]
  simpa only [he] using h (Equiv.refl _) (fun _ => true)

theorem measurableSet_orbitSet (hX : Measurable X) (j : ℕ) :
    MeasurableSet (orbitSet X j) := by
  simp only [orbitSet, Set.ofPred_forall]
  refine MeasurableSet.iInter fun π => MeasurableSet.iInter fun s => ?_
  have hm : Measurable (fun σ : SpinConfiguration 2 => σ ∘ signedPermutation π (direction ∘ s)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  exact measurableSet_le (continuous_abs.measurable.comp (hX.comp hm)) measurable_const

theorem orbitCut_bounded (hX : Measurable X) (j : ℕ) : IsBoundedObservable (orbitCut X j) := by
  refine ⟨hX.indicator (measurableSet_orbitSet hX j), j, fun σ => ?_⟩
  by_cases h : σ ∈ orbitSet X j
  · rw [orbitCut, Set.indicator_of_mem h]
    exact abs_le_of_mem_orbitSet h
  rw [orbitCut, Set.indicator_of_notMem h, abs_zero]
  exact Nat.cast_nonneg _

theorem orbitCut_dependsOn (hX : DependsOn X (box r : Set Site)) (j : ℕ) :
    DependsOn (orbitCut X j) (box r : Set Site) := by
  classical
  intro σ τ h
  have he : σ ∈ orbitSet X j ↔ τ ∈ orbitSet X j := by
    refine forall_congr' fun π => forall_congr' fun s => ?_
    have eq : X (σ ∘ signedPermutation π (direction ∘ s)) =
        X (τ ∘ signedPermutation π (direction ∘ s)) :=
      hX (fun x hx => h _ (signedPermutation_mem_box π s hx))
    rw [eq]
  simp only [orbitCut, Set.indicator_apply, he, hX h]

theorem orbitCut_projected (hp : project p X = X) (j : ℕ) :
    project p (orbitCut X j) = orbitCut X j := by
  classical
  funext σ
  by_cases hs : σ ∈ orbitSet X j
  · simpa only [project, orbitCut, Set.indicator_apply, orbitSet_rotate, hs, ↓reduceIte]
      using congrFun hp σ
  simp only [project, orbitCut, Set.indicator_apply, orbitSet_rotate, hs, ↓reduceIte, mul_zero,
    Finset.sum_const_zero]

theorem IntegrableProbe.admissible_cut (hX : IntegrableProbe p X) (j : ℕ) :
    Admissible p (orbitCut X j) := by
  classical
  obtain ⟨r, hr⟩ := hX.supported
  obtain ⟨hm, hb⟩ := orbitCut_bounded hX.measurable j
  refine ⟨hm, hb, ⟨r, orbitCut_dependsOn hr j⟩, ?_, orbitCut_projected hX.projected j⟩
  intro O σ τ h
  have he : τ ∈ orbitSet X j ↔ σ ∈ orbitSet X j := by
    refine forall_congr' fun π => forall_congr' fun s => ?_
    rw [hX.orthogonal O (σ ∘ signedPermutation π (direction ∘ s))
      (τ ∘ signedPermutation π (direction ∘ s)) (fun x => h _)]
  simp only [orbitCut, Set.indicator_apply, he, hX.orthogonal O σ τ h]

theorem orbitCut_eventually (X : Observable) (σ : SpinConfiguration 2) :
    ∀ᶠ j in atTop, orbitCut X j σ = X σ := by
  have he : ∀ᶠ j in atTop, σ ∈ orbitSet X j := by
    refine eventually_all.mpr fun π => eventually_all.mpr fun s => ?_
    exact tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  exact he.mono fun _ hj => Set.indicator_of_mem hj X

theorem orbitCut_eq_of_bounded (hX : IsBoundedObservable X) :
    ∀ᶠ j in atTop, orbitCut X j = X := by
  obtain ⟨C, hC⟩ := hX.2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with j hj
  funext σ
  exact Set.indicator_of_mem (s := orbitSet X j) (fun _ _ => (hC _).trans hj) X

theorem orbitCut_bound (X : Observable) (j : ℕ) (σ : SpinConfiguration 2) :
    |orbitCut X j σ| ≤ |X σ| ∧ |orbitCut X j σ - X σ| ≤ |X σ| := by
  by_cases h : σ ∈ orbitSet X j
  · simp only [orbitCut, Set.indicator_of_mem h, sub_self, abs_zero, le_refl, abs_nonneg, and_self]
  simp only [orbitCut, Set.indicator_of_notMem h, zero_sub, abs_neg, abs_zero, le_refl,
    abs_nonneg, and_self]

/-- The cutoff converges in the first absolute moment under every law
for which the original observable is integrable. -/
theorem orbitCut_L1 {μ : Measure (SpinConfiguration 2)} (hX : Measurable X)
    (hi : Integrable X μ) :
    Tendsto (fun j => ∫ σ, |orbitCut X j σ - X σ| ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero (SpinConfiguration 2) ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun σ => |X σ|) ?_ hi.abs ?_ ?_
  · exact fun j => (continuous_abs.measurable.comp
      ((orbitCut_bounded hX j).1.sub hX)).aestronglyMeasurable
  · intro j
    filter_upwards with σ
    rw [Real.norm_eq_abs, abs_abs]
    exact (orbitCut_bound _ _ _).2
  · filter_upwards with σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [orbitCut_eventually X σ] with j hj
    rw [hj, sub_self, abs_zero]

theorem IntegrableProbe.tendsto_prediction (hX : IntegrableProbe p X)
    (hs : DependsOn X (box r : Set Site)) {n : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    Tendsto (fun j => prediction (orbitCut X j) n) atTop (𝓝 (prediction X n)) := by
  have hi := hX.integrable_free hs hn hr
  exact tendsto_prediction_of_L1 hn hX.measurable hi (orbitCut_bounded hX.measurable)
    (orbitCut_L1 hX.measurable hi)

/-- The same truncation converges in the antipodal reading under the
original infinite-volume free state at each fixed measurement length. -/
theorem IntegrableProbe.tendsto_antipodal (hX : IntegrableProbe p X)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (Δ : ℝ) (n : ℕ) :
    Tendsto (fun j => antipodal ν Δ p (orbitCut X j) n) atTop (𝓝 (antipodal ν Δ p X n)) := by
  let y := n • ray p
  let Q : Observable := fun σ => (σ y).val 0 * (σ (-y)).val 0
  have hQ : IsBoundedObservable Q := pair_bounded y
  obtain ⟨C, hC⟩ := hQ.2
  have hi : Integrable (fun σ => X σ * Q σ) ν.toMeasure :=
    (hX.integrable_state hν).mul_bdd hQ.1.aestronglyMeasurable (c := C)
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hC σ)
  have ht : Tendsto (fun j => ∫ σ, orbitCut X j σ * Q σ ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, X σ * Q σ ∂ν.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun σ => |X σ * Q σ|) ?_ hi.abs ?_ ?_
    · exact fun j => ((orbitCut_bounded hX.measurable j).1.mul hQ.1).aestronglyMeasurable
    · intro j
      filter_upwards with σ
      rw [Real.norm_eq_abs, abs_mul (orbitCut X j σ) (Q σ), abs_mul (X σ) (Q σ)]
      exact mul_le_mul_of_nonneg_right (orbitCut_bound _ _ _).1 (abs_nonneg _)
    · filter_upwards with σ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [orbitCut_eventually X σ] with j hj
      rw [hj]
  exact (ht.const_mul _).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
