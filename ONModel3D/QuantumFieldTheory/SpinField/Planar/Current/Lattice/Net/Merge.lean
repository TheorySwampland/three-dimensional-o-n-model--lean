module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Cube

/-!
# Freezing all cubes except one

Put one configuration into the first cube and another outside. A function
of several cubes becomes a function of the first cube with parameters. Its
averages depend measurably on the parameters. The first good point of the
net defines a finite partition by the other cubes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology ENNReal

variable {r N : ℕ} {x : Site} {S : Set Site} {F X : Observable}

/-- Put τ into the cube at x and keep ω elsewhere. -/
def merge (x : Site) (r : ℕ) (τ ω : SpinConfiguration 2) : SpinConfiguration 2 :=
  fun u => if u - x ∈ box r then τ (u - x) else ω u

theorem merge_self (x : Site) (r : ℕ) (σ : SpinConfiguration 2) :
    merge x r (shift x σ) σ = σ := by
  funext u
  simp only [merge, shift]
  split
  · rw [add_sub_cancel]
  · rfl

theorem merge_measurable (x : Site) (r : ℕ) :
    Measurable fun z : SpinConfiguration 2 × SpinConfiguration 2 => merge x r z.1 z.2 := by
  refine Measurable.of_eval fun u => ?_
  by_cases h : u - x ∈ box r
  · simp only [merge, h, ite_true]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [merge, h, ite_false]
    exact (measurable_pi_apply _).comp measurable_snd

/-- The function of the first cube with the other spins frozen. -/
def slice (x : Site) (r : ℕ) (F : Observable) (ω : SpinConfiguration 2) : Observable :=
  fun τ => F (merge x r τ ω)

theorem slice_cube (hF : IsUnit F) (ω : SpinConfiguration 2) : IsCube (slice x r F ω) r := by
  refine ⟨⟨hF.measurable.comp ((merge_measurable x r).comp (measurable_id.prodMk measurable_const)),
    fun τ => hF.bound _⟩, fun τ τ' he => congrArg F (funext fun u => ?_)⟩
  simp only [merge]
  split
  · next h => exact he _ h
  · rfl

/-- Outside the first cube the function reads only S. -/
theorem slice_congr (hF : DependsOn F ({u | u - x ∈ box r} ∪ S)) {ω ω' : SpinConfiguration 2}
    (h : ∀ u ∈ S, ω u = ω' u) : slice x r F ω = slice x r F ω' := by
  funext τ
  refine hF fun u hu => ?_
  simp only [merge]
  split
  · rfl
  · next hn => exact h u (hu.resolve_left hn)

/-- The averaged error of one net point with frozen parameters. -/
def gap (x : Site) (r : ℕ) (F X : Observable) (z : SpinConfiguration 2 × SpinConfiguration 2) : ℝ :=
  veil r (fun τ => slice x r F z.2 τ - X τ) z.1

theorem gap_measurable (hF : Measurable F) (hX : Measurable X) : Measurable (gap x r F X) := by
  let κ : Kernel (SpinConfiguration 2 × SpinConfiguration 2) (SpinConfiguration 2) :=
    (specification 2 betaChi (box (2 * r - 1))).comap Prod.fst measurable_fst
  have hf : StronglyMeasurable fun y : (SpinConfiguration 2 × SpinConfiguration 2) ×
      SpinConfiguration 2 => F (merge x r y.2 y.1.2) - X y.2 :=
    ((hF.comp ((merge_measurable x r).comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst)))).sub (hX.comp measurable_snd)).stronglyMeasurable
  exact (hf.integral_kernel_prod_right' (κ := κ)).measurable

theorem gap_bound (hF : IsUnit F) (hX : IsUnit X)
    (z : SpinConfiguration 2 × SpinConfiguration 2) : |gap x r F X z| ≤ 2 := by
  refine Displacement.Report.estimate (2 * r) (fun τ => ?_) z.1
  have h₁ : |slice x r F z.2 τ| ≤ 1 := hF.bound (merge x r τ z.2)
  have h₂ := hX.bound τ
  exact (abs_sub _ _).trans (by linarith)

/-- Mean square of the averaged error. -/
def defect (x : Site) (r : ℕ) (F X : Observable) (ω : SpinConfiguration 2) : ℝ :=
  ∫ w, gap x r F X (w, ω) ^ 2 ∂(freeLaw (box (4 * r))).toMeasure

theorem defect_measurable (hF : Measurable F) (hX : Measurable X) :
    Measurable (defect x r F X) :=
  ((gap_measurable hF hX).pow_const 2).stronglyMeasurable.integral_prod_left'.measurable

theorem defect_congr (hF : DependsOn F ({u | u - x ∈ box r} ∪ S)) {ω ω' : SpinConfiguration 2}
    (h : ∀ u ∈ S, ω u = ω' u) : defect x r F X ω = defect x r F X ω' := by
  simp only [defect, gap, slice_congr hF h]

/-- The parameters for which j is the first net point with error at most δ. -/
def chosen (x : Site) (r : ℕ) (F : Observable) (X : Fin N → Observable) (δ : ℝ) (j : Fin N) :
    Set (SpinConfiguration 2) :=
  {ω | defect x r F (X j) ω ≤ δ ∧ ∀ i < j, δ < defect x r F (X i) ω}

theorem chosen_measurable (hF : Measurable F) {X : Fin N → Observable}
    (hX : ∀ j, Measurable (X j)) (δ : ℝ) (j : Fin N) :
    MeasurableSet (chosen x r F X δ j) := by
  have he : chosen x r F X δ j = {ω | defect x r F (X j) ω ≤ δ} ∩
      {ω | ∀ i < j, δ < defect x r F (X i) ω} := by
    ext ω
    exact Iff.rfl
  rw [he]
  refine (measurableSet_le (defect_measurable hF (hX j)) measurable_const).inter ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (defect_measurable hF (hX i))

/-- Exactly one part contains the parameters. -/
theorem chosen_unique {X : Fin N → Observable} {δ : ℝ} {ω : SpinConfiguration 2}
    (h : ∃ j, defect x r F (X j) ω ≤ δ) :
    ∃ j, ω ∈ chosen x r F X δ j ∧ ∀ i, i ≠ j → ω ∉ chosen x r F X δ i := by
  classical
  obtain ⟨j, hj, hm⟩ := (Set.toFinite {j | defect x r F (X j) ω ≤ δ}).exists_minimal h
  have hlt (i : Fin N) (hi : i < j) : δ < defect x r F (X i) ω := by
    by_contra! hn
    exact hi.not_ge (hm hn hi.le)
  refine ⟨j, ⟨hj, hlt⟩, fun i hij ⟨hi, hi'⟩ => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hlt i h).not_ge hi
  · exact (hi' j h).not_ge hj

/-- The indicator of one part. -/
def part (x : Site) (r : ℕ) (F : Observable) (X : Fin N → Observable) (δ : ℝ) (j : Fin N) :
    Observable := (chosen x r F X δ j).indicator fun _ => 1

theorem part_unit (hF : Measurable F) {X : Fin N → Observable} (hX : ∀ j, Measurable (X j))
    (δ : ℝ) (j : Fin N) : IsUnit (part x r F X δ j) := by
  refine ⟨measurable_const.indicator (chosen_measurable hF hX δ j), fun ω => ?_⟩
  by_cases h : ω ∈ chosen x r F X δ j
  · rw [part, Set.indicator_of_mem h, abs_one]
  · rw [part, Set.indicator_of_notMem h, abs_zero]
    exact zero_le_one

theorem part_dep (hF : DependsOn F ({u | u - x ∈ box r} ∪ S)) (X : Fin N → Observable) (δ : ℝ)
    (j : Fin N) : DependsOn (part x r F X δ j) S := by
  intro ω ω' he
  have hd (i : Fin N) : defect x r F (X i) ω = defect x r F (X i) ω' := defect_congr hF he
  have hm : ω ∈ chosen x r F X δ j ↔ ω' ∈ chosen x r F X δ j := by
    simp only [chosen, Set.mem_ofPred_eq, hd]
  by_cases h : ω ∈ chosen x r F X δ j
  · rw [part, Set.indicator_of_mem h, Set.indicator_of_mem (hm.mp h)]
  · rw [part, Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (hm.mpr h')]

/-- A sum over the parts has one term. -/
theorem part_sum {X : Fin N → Observable} {δ : ℝ} {ω : SpinConfiguration 2} {j : Fin N}
    (hj : ω ∈ chosen x r F X δ j) (hi : ∀ i, i ≠ j → ω ∉ chosen x r F X δ i) (c : Fin N → ℝ) :
    ∑ i, c i * part x r F X δ i ω = c j := by
  rw [Finset.sum_eq_single j]
  · rw [part, Set.indicator_of_mem hj, mul_one]
  · intro i _ hij
    rw [part, Set.indicator_of_notMem (hi i hij), mul_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
