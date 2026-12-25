module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Solve

/-! The remaining function after the steps of a scheme, moderate.md, section 四. Its
conditional mean given the coordinates which have been read stays small, and at the end
all coordinates have been read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory Function

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  {ι : Type} [Fintype ι] [LinearOrder ι]
  {D : Data I C} {ρ : Table I C → ℝ} {ε : ℝ}
  {F : Table I C → ℝ} {A : Scheme ι I C}

section Basic

variable (hD : D.Valid) (hS : StepBound D ρ) (hA : A.Proper) (hε : 0 < ε) (hF : Tame F)
include hD hS hA hε hF

theorem solve_admissible_aux (j : ι) :
    Tame (remains D ρ ε F A (Finset.univ.filter (· < j))) ∧
      Smooth (A.coord j) (solve D ρ ε F A j).1 (solve D ρ ε F A j).2.1 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h : Tame (remains D ρ ε F A (Finset.univ.filter (· < j))) :=
      hF.sub (Tame.sum _ fun i hi => by
        have h1 := (ih i (Finset.mem_filter.mp hi).2).2
        exact hD.tame_flux h1.tame h1.tame')
    refine ⟨h, ?_⟩
    rw [solve_eq]
    exact (stepField_smooth hS hA hε h j).1

theorem tame_remains (s : Finset ι) : Tame (remains D ρ ε F A s) :=
  hF.sub (Tame.sum _ fun i _ => by
    have h1 := (solve_admissible_aux hD hS hA hε hF i).2
    exact hD.tame_flux h1.tame h1.tame')

/-- The fields of all steps are admissible. -/
theorem solve_admissible : Admissible A (fun j => (solve D ρ ε F A j).1)
    (fun j => (solve D ρ ε F A j).2.1) fun j => (solve D ρ ε F A j).2.2 := by
  have h (j) := tame_remains hD hS hA hε hF (Finset.univ.filter (· < j))
  constructor
  · exact fun j => (solve_admissible_aux hD hS hA hε hF j).2
  · intro j
    rw [solve_eq]
    exact (stepField_smooth hS hA hε (h j) j).2
  · intro j z hz
    rw [solve_eq]
    exact stepField_vanish j hz
  · intro j z z' hz
    rw [solve_eq]
    exact stepField_known hS hA hε (h j) j z z' hz

end Basic

/-- The conditional mean of what remains, given the coordinates which have been read. -/
def rest (D : Data I C) (ρ : Table I C → ℝ) (ε : ℝ) (F : Table I C → ℝ) (A : Scheme ι I C)
    (s : Finset ι) (z : Table I C) : ℝ := expect ρ (A.seen s z) (remains D ρ ε F A s) z

/-- The error of one step for a fixed past. -/
def slack (D : Data I C) (ρ : Table I C → ℝ) (ε : ℝ) (κ : I × C) (G : Table I C → ℝ)
    (S : Finset (I × C)) (z : Table I C) : ℝ :=
  if κ ∈ S then 0 else
    expect ρ (insert κ S) (fun y => G y - D.flux κ (solution D ρ ε S κ G).1
      (solution D ρ ε S κ G).2.1 y) z - expect ρ S G z

omit [LinearOrder ι] in
theorem tame_seen (h : ∀ j, MeasurableSet (A.act j)) (s : Finset ι)
    {f : Finset (I × C) → Table I C → ℝ} (hf : ∀ S, Tame (f S)) :
    Tame fun z => f (A.seen s z) z := by
  choose K hK using fun S => (hf S).bounded
  exact ⟨Scheme.measurable_seen_choice h s fun S => (hf S).measurable, ∑ S, |K S|, fun z hz =>
    ((hK _ z hz).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun S => |K S|) (fun S _ => abs_nonneg _) (Finset.mem_univ _))⟩

section Step

variable (hD : D.Valid) (hS : StepBound D ρ) (hA : A.Proper)
  (hε : 0 < ε) (hF : Tame F)
include hD hS hA hε hF

omit hD hS hε hF in
/-- One more step changes the conditional mean by its error. -/
theorem rest_insert (j : ι) (z : Table I C) :
    rest D ρ ε F A (insert j (Finset.univ.filter (· < j))) z =
      rest D ρ ε F A (Finset.univ.filter (· < j)) z + (A.act j).indicator (fun z =>
        slack D ρ ε (A.coord j) (remains D ρ ε F A (Finset.univ.filter (· < j)))
          (A.past j z) z) z := by
  classical
  let s : Finset ι := Finset.univ.filter (· < j)
  let G := remains D ρ ε F A s
  have hj : j ∉ s := by simp [s]
  have hr (y : Table I C) : remains D ρ ε F A (insert j s) y =
      G y - D.flux (A.coord j) (stepField D ρ ε A j G).1 (stepField D ρ ε A j G).2.1 y := by
    simp only [G, s, remains, Finset.sum_insert hj, solve_eq j]
    ring
  have hp : A.seen s z = A.past j z := congrFun (A.seen_before j) z
  by_cases hz : z ∈ A.act j
  · have h1 : A.seen (insert j s) z = insert (A.coord j) (A.past j z) := by
      rw [← hp]
      simp only [Scheme.seen, Finset.filter_insert, hz, ite_true, Finset.image_insert]
    have hn := hA.fresh j z hz
    rw [Set.indicator_of_mem hz, slack, ite_eq_right hn, rest, rest, h1, hp, add_sub_cancel]
    refine expect_congr fun u => ?_
    rw [hr]
    have ha : ∀ κ ∈ A.past j z, z κ = (insert (A.coord j) (A.past j z)).piecewise z u κ :=
      fun κ hκ => (Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_of_mem hκ)).symm
    simp only [stepField, Data.flux, hA.past_eq ha, (hA.known j _ _ ha).mp hz, ite_true]
    rfl
  · have h1 : A.seen (insert j s) z = A.past j z := by
      rw [← hp]
      simp only [Scheme.seen, Finset.filter_insert, hz, ite_false]
    rw [Set.indicator_of_notMem hz, add_zero, rest, rest, h1, hp]
    refine expect_congr fun u => ?_
    have ha : ∀ κ ∈ A.past j z, z κ = (A.past j z).piecewise z u κ :=
      fun κ hκ => (Finset.piecewise_eq_of_mem _ _ _ hκ).symm
    rw [hr]
    simp only [stepField, Data.flux, mt (hA.known j _ _ ha).mpr hz, ite_false, mul_zero, zero_mul,
      add_zero, neg_zero, sub_zero]
    rfl

omit [Fintype ι] [LinearOrder ι] hD hA hF in
theorem integral_slack_le {κ : I × C} {G : Table I C → ℝ} (hG : Tame G) (S : Finset (I × C)) :
    ∫ z, slack D ρ ε κ G S z ^ 2 ∂D.law ≤ ε := by
  by_cases h : κ ∈ S
  · simp only [slack, h, ite_true]
    simpa using hε.le
  · simp only [slack, h, ite_false]
    exact (hS.solves hε h hG).2.2.2.2

end Step

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
