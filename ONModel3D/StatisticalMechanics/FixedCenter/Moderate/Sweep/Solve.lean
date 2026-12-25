module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Past
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Smooth
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Marginal

/-! The fields along a scheme, moderate.md, section 四. Every step removes the part of the
remaining function which its coordinate adds to the past. The field of a step is a function
of the remaining function only, so it depends only on the steps up to it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory Function

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- The density of the readings in one coordinate. -/
def StepBound (D : Data I C) (ρ : Table I C → ℝ) : Prop :=
  ∀ (S : Finset (I × C)) (κ : I × C), κ ∉ S → ∀ F : Table I C → ℝ, Tame F → ∀ ε : ℝ, 0 < ε →
    ∃ w w' w'' : Table I C → ℝ, Smooth κ w w' ∧ Smooth κ w' w'' ∧
      Reads (insert κ S) w ∧ Reads (insert κ S) w' ∧
      ∫ z, (expect ρ (insert κ S) (fun y => F y - D.flux κ w w' y) z -
        expect ρ S F z) ^ 2 ∂D.law ≤ ε

/-- A field with its two derivatives. -/
abbrev Triple (I C : Type) := (Table I C → ℝ) × (Table I C → ℝ) × (Table I C → ℝ)

/-- The requirements on the field of one step. -/
def Solves (D : Data I C) (ρ : Table I C → ℝ) (ε : ℝ) (S : Finset (I × C)) (κ : I × C)
    (F : Table I C → ℝ) (q : Triple I C) : Prop :=
  Smooth κ q.1 q.2.1 ∧ Smooth κ q.2.1 q.2.2 ∧ Reads (insert κ S) q.1 ∧ Reads (insert κ S) q.2.1 ∧
    ∫ z, (expect ρ (insert κ S) (fun y => F y - D.flux κ q.1 q.2.1 y) z -
      expect ρ S F z) ^ 2 ∂D.law ≤ ε

open Classical in
/-- A choice of the field of one step for a fixed past. -/
def solution (D : Data I C) (ρ : Table I C → ℝ) (ε : ℝ) (S : Finset (I × C)) (κ : I × C)
    (F : Table I C → ℝ) : Triple I C :=
  if h : ∃ q, Solves D ρ ε S κ F q then h.choose else 0

theorem StepBound.solves {D : Data I C} {ρ : Table I C → ℝ} (h : StepBound D ρ) {ε : ℝ}
    (hε : 0 < ε) {S : Finset (I × C)} {κ : I × C} (hκ : κ ∉ S) {F : Table I C → ℝ}
    (hF : Tame F) : Solves D ρ ε S κ F (solution D ρ ε S κ F) := by
  obtain ⟨w, w', w'', h1⟩ := h S κ hκ F hF ε hε
  have he : ∃ q, Solves D ρ ε S κ F q := ⟨(w, w', w''), h1⟩
  rw [solution, dite_eq_left he]
  exact he.choose_spec

variable {ι : Type} [Fintype ι] [LinearOrder ι]

open Classical in
/-- The field of the step `j` for the remaining function `F`. -/
def stepField (D : Data I C) (ρ : Table I C → ℝ) (ε : ℝ) (A : Scheme ι I C) (j : ι)
    (F : Table I C → ℝ) : Triple I C :=
  let q (z : Table I C) := solution D ρ ε (A.past j z) (A.coord j) F
  (fun z => if z ∈ A.act j then (q z).1 z else 0,
    fun z => if z ∈ A.act j then (q z).2.1 z else 0,
    fun z => if z ∈ A.act j then (q z).2.2 z else 0)

/-- The fields of all steps. -/
def solve (D : Data I C) (ρ : Table I C → ℝ) (ε : ℝ) (F : Table I C → ℝ) (A : Scheme ι I C)
    (j : ι) : Triple I C :=
  stepField D ρ ε A j fun z => F z - ∑ i : {i // i < j},
    D.flux (A.coord i) (solve D ρ ε F A i).1 (solve D ρ ε F A i).2.1 z
termination_by (wellFounded_lt (α := ι)).wrap j
decreasing_by exact i.2

/-- What remains after the steps in `s`. -/
def remains (D : Data I C) (ρ : Table I C → ℝ) (ε : ℝ) (F : Table I C → ℝ) (A : Scheme ι I C)
    (s : Finset ι) (z : Table I C) : ℝ :=
  F z - ∑ i ∈ s, D.flux (A.coord i) (solve D ρ ε F A i).1 (solve D ρ ε F A i).2.1 z

variable {D : Data I C} {ρ : Table I C → ℝ} {ε : ℝ} {F : Table I C → ℝ} {A A' : Scheme ι I C}

theorem solve_eq (j : ι) : solve D ρ ε F A j =
    stepField D ρ ε A j (remains D ρ ε F A (Finset.univ.filter (· < j))) := by
  rw [solve]
  congr 1
  funext z
  rw [remains, Finset.sum_subtype (p := (· < j)) _ (fun i => by simp)
    fun i => D.flux (A.coord i) (solve D ρ ε F A i).1 (solve D ρ ε F A i).2.1 z]

/-- The field of a step depends only on the steps up to it. -/
theorem solve_congr (j : ι) (h : ∀ i ≤ j, A.coord i = A'.coord i ∧ A.act i = A'.act i) :
    solve D ρ ε F A j = solve D ρ ε F A' j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h1 : remains D ρ ε F A (Finset.univ.filter (· < j)) =
        remains D ρ ε F A' (Finset.univ.filter (· < j)) := by
      funext z
      refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
      have hij : i < j := (Finset.mem_filter.mp hi).2
      rw [ih i hij fun k hk => h k (hk.trans hij.le), (h i hij.le).1]
    have h2 : A.past j = A'.past j := funext fun z => Scheme.past_congr (fun i hi => h i hi.le) z
    rw [solve_eq, solve_eq, h1, stepField, stepField, h2, (h j le_rfl).1, (h j le_rfl).2]

section Field

variable (hS : StepBound D ρ) (hA : A.Proper) (hε : 0 < ε) {G : Table I C → ℝ} (hG : Tame G)
  (j : ι)
include hS hA hε hG

theorem stepField_solves {z : Table I C} (hz : z ∈ A.act j) :
    Solves D ρ ε (A.past j z) (A.coord j) G (solution D ρ ε (A.past j z) (A.coord j) G) :=
  hS.solves hε (hA.fresh j z hz) hG

omit hS hε hG in
open Classical in
private theorem tame_part {f : Triple I C → Table I C → ℝ}
    (hf : ∀ S, A.coord j ∉ S → Tame (f (solution D ρ ε S (A.coord j) G))) :
    Tame fun z => if z ∈ A.act j then f (solution D ρ ε (A.past j z) (A.coord j) G) z else 0 := by
  let g (S : Finset (I × C)) (z : Table I C) : ℝ :=
    if A.coord j ∉ S then f (solution D ρ ε S (A.coord j) G) z else 0
  have hg (S) : Tame (g S) := by
    by_cases h : A.coord j ∉ S
    · simpa only [g, h, not_false_eq_true, ite_true] using hf S h
    · simpa only [g, h, ite_false] using Tame.const 0
  have he : (fun z => if z ∈ A.act j then f (solution D ρ ε (A.past j z) (A.coord j) G) z
      else 0) = fun z => if z ∈ A.act j then g (A.past j z) z else 0 := by
    funext z
    by_cases hz : z ∈ A.act j
    · simp only [hz, ite_true, g, hA.fresh j z hz, not_false_eq_true]
    · simp only [hz, ite_false]
  rw [he]
  choose K hK using fun S => (hg S).bounded
  refine ⟨Measurable.ite (hA.measurable j)
    (hA.measurable_choice j fun S => (hg S).measurable) measurable_const,
    ∑ S, |K S|, fun z hz => ?_⟩
  have h1 : 0 ≤ ∑ S, |K S| := Finset.sum_nonneg fun S _ => abs_nonneg _
  split_ifs
  · exact ((hK _ z hz).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun S => |K S|) (fun S _ => abs_nonneg _) (Finset.mem_univ _))
  · simpa using h1

theorem stepField_smooth :
    Smooth (A.coord j) (stepField D ρ ε A j G).1 (stepField D ρ ε A j G).2.1 ∧
      Smooth (A.coord j) (stepField D ρ ε A j G).2.1 (stepField D ρ ε A j G).2.2 := by
  have hs (S) (h : A.coord j ∉ S) := hS.solves hε h hG
  have h1 := tame_part hA j (f := fun q => q.1) fun S h => (hs S h).1.tame
  have h2 := tame_part hA j (f := fun q => q.2.1) fun S h => (hs S h).1.tame'
  have h3 := tame_part hA j (f := fun q => q.2.2) fun S h => (hs S h).2.1.tame'
  refine ⟨⟨h1, h2, fun z => ?_⟩, ⟨h2, h3, fun z => ?_⟩⟩
  all_goals
    by_cases hz : z ∈ A.act j
    · simp only [stepField, hA.act_update, hz, ite_true, hA.past_update (hA.fresh j z hz)]
      first
      | exact (hs _ (hA.fresh j z hz)).1.deriv z
      | exact (hs _ (hA.fresh j z hz)).2.1.deriv z
    · simp only [stepField, hA.act_update, hz, ite_false]
      exact hasDerivAt_const _ _

omit hS hA hε hG in
theorem stepField_vanish {z : Table I C} (hz : z ∉ A.act j) :
    (stepField D ρ ε A j G).1 z = 0 ∧ (stepField D ρ ε A j G).2.1 z = 0 := by
  simp only [stepField, hz, ite_false, and_self]

theorem stepField_known (z z' : Table I C)
    (h : ∀ κ ∈ insert (A.coord j) (A.past j z), z κ = z' κ) :
    (stepField D ρ ε A j G).1 z = (stepField D ρ ε A j G).1 z' ∧
      (stepField D ρ ε A j G).2.1 z = (stepField D ρ ε A j G).2.1 z' := by
  have h0 : ∀ κ ∈ A.past j z, z κ = z' κ := fun κ hκ => h κ (Finset.mem_insert_of_mem hκ)
  have h1 := hA.known j z z' h0
  by_cases hz : z ∈ A.act j
  · have h2 := stepField_solves hS hA hε hG j hz
    simp only [stepField, hz, h1.mp hz, ite_true, hA.past_eq h0]
    exact ⟨h2.2.2.1 z z' h, h2.2.2.2.1 z z' h⟩
  · simp only [stepField, hz, mt h1.mpr hz, ite_false, and_self]

end Field

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
