module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Positive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Drop

/-! The two-point functions of the first two charges in a boundary state,
large-charge/tensorhardy.md (6) and continuity/prediction.md (3), (6): symmetry and
order of the axial values, differences across an empty strip, comparison of two
axial values and of the axis sum with the box sum. All constants are absolute. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {k : ℕ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_reading (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hk : k = 1 ∨ k = 2) :
    ∃ φ : Spin N → ℝ, IsReading ν φ (charge i j k ν) := by
  rcases hk with rfl | rfl
  · exact ⟨_,reading_one h i j⟩
  · exact ⟨_,reading_two h hij⟩

theorem charge_one_eq (h : Threshold.BoundaryState β ν) (i j : Fin N) (x : Site) :
    charge i j 1 ν x = 2 / N * spinTwoPoint ν x :=
  charge_one (Threshold.signed_input h.pos h.zero h.stationary h.gibbs).2.1 h.stationary i j x

section Order
variable (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hk : k = 1 ∨ k = 2)
include h hij hk

theorem charge_nonneg (x : Site) : 0 ≤ charge i j k ν x := by
  obtain ⟨_,hr⟩ := exists_reading h hij hk
  exact hr.nonneg x

theorem charge_neg (x : Site) : charge i j k ν (-x) = charge i j k ν x := by
  obtain ⟨_,hr⟩ := exists_reading h hij hk
  exact hr.neg x

/-- Invariance under permutations and sign changes of the coordinates. -/
theorem charge_cubic (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ)
    (hε : ∀ l, ε l = 1 ∨ ε l = -1) (x : Site) :
    charge i j k ν (signedPermutation π ε x) = charge i j k ν x := by
  obtain ⟨_,hr⟩ := exists_reading h hij hk
  exact hr.cubic π ε hε x

theorem axis_antitone : Antitone fun r => charge i j k ν (axis r) := by
  obtain ⟨_,hr⟩ := exists_reading h hij hk
  exact hr.antitone

theorem axis_logConvex (m n : ℕ) : charge i j k ν (axis (m + n)) ^ 2 ≤
    charge i j k ν (axis (2 * m)) * charge i j k ν (axis (2 * n)) := by
  obtain ⟨_,hr⟩ := exists_reading h hij hk
  exact hr.logConvex (by ring)

theorem charge_le_axis {x : Site} {r : ℕ} (hx : (r : ℝ) ≤ ‖x‖) :
    charge i j k ν x ≤ charge i j k ν (axis r) := by
  obtain ⟨_,hr⟩ := exists_reading h hij hk
  exact hr.le_axis hx

theorem axis_pos (r : ℕ) : 0 < charge i j k ν (axis r) := by
  rcases hk with rfl | rfl
  · exact (reading_one h i j).pos (single_pos h i j) r
  · exact (reading_two h hij).pos (double_pos h hij) r

/-- Nearest-neighbour differences at distance at least `R`, in every direction. -/
theorem charge_gradient {x : Site} {R : ℕ} (hR : 16 ≤ R) (hx : (R : ℝ) ≤ ‖x‖) (m : Fin 3) :
    |charge i j k ν (x + Pi.single m 1) - charge i j k ν x| ≤
      16 / R * charge i j k ν (axis (R / 4)) := by
  obtain ⟨_,hr⟩ := exists_reading h hij hk
  exact hr.gradient hR hx m

end Order

/-- At a doubling scale the kernel stays within half of its axial value in a cube of
proportional size. -/
theorem charge_near (K : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {N : ℕ+} {β : ℝ} {i j : Fin N} {k : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration N)}, Threshold.BoundaryState β ν → i ≠ j →
      (k = 1 ∨ k = 2) → ∀ (s : ℕ) (w : Site),
        charge i j k ν (axis (s / 8)) ≤ K * charge i j k ν (axis s) → ‖w - axis s‖ ≤ δ * s →
          |charge i j k ν w - charge i j k ν (axis s)| ≤ charge i j k ν (axis s) / 2 := by
  obtain ⟨δ,h0,h1,hn⟩ := IsReading.near K
  refine ⟨δ,h0,h1,?_⟩
  intro N β i j k ν h hij hk
  obtain ⟨_,hr⟩ := exists_reading h hij hk
  exact hn hr

/-- The axial values decay at least inversely from every scale on. -/
theorem axis_ratio : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ} {i j : Fin N} {k : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration N)}, Threshold.BoundaryState β ν → i ≠ j →
      (k = 1 ∨ k = 2) → ∀ r R : ℕ, 1 ≤ r → r ≤ R →
        charge i j k ν (axis R) ≤ C * ((r : ℝ) / R) * charge i j k ν (axis r) := by
  obtain ⟨C,h0,hc⟩ := IsReading.ratio
  refine ⟨C,h0,?_⟩
  intro N β i j k ν h hij hk
  obtain ⟨_,hr⟩ := exists_reading h hij hk
  exact hc hr

/-- The axis sum and the box sum are comparable at every radius. -/
theorem axis_sum : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ} {i j : Fin N} {k : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration N)}, Threshold.BoundaryState β ν → i ≠ j →
      (k = 1 ∨ k = 2) → ∀ R : ℕ,
        (∑ u ∈ Finset.range (R + 1), (1 + (u : ℝ)) ^ 2 * charge i j k ν (axis u) ≤
          C * ∑ x ∈ box R, charge i j k ν x) ∧
        ∑ x ∈ box R, charge i j k ν x ≤
          C * ∑ u ∈ Finset.range (R + 1), (1 + (u : ℝ)) ^ 2 * charge i j k ν (axis u) := by
  obtain ⟨C,h0,hc⟩ := IsReading.axisSum_le
  refine ⟨max C 26,lt_max_of_lt_left h0,?_⟩
  intro N β i j k ν h hij hk R
  obtain ⟨_,hr⟩ := exists_reading h hij hk
  refine ⟨(hc hr R).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Finset.sum_nonneg fun x _ => hr.nonneg x)),(hr.box_sum_le R).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)⟩
  exact Finset.sum_nonneg fun u _ => mul_nonneg (by positivity) (hr.nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis
