module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Past
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Square

/-! The square inequality along a scheme, moderate.md, section 四. For every
table one step reads a given coordinate, and the field of the coordinate is the field of
this step. Of two coordinates the one which is read first does not know the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory Function

variable {ι I C : Type} [Fintype ι] [LinearOrder ι] [DecidableEq I] [DecidableEq C]
  {A : Scheme ι I C} {w w' w'' : ι → Table I C → ℝ} {κ l : I × C} {z : Table I C}

/-- The sum of the fields of all steps with the coordinate `κ`. -/
def gather (A : Scheme ι I C) (w : ι → Table I C → ℝ) (κ : I × C) (z : Table I C) : ℝ :=
  ∑ j, if A.coord j = κ then w j z else 0

/-- The coordinate `κ` is read before the coordinate `l`. -/
def Before (A : Scheme ι I C) (κ l : I × C) : Set (Table I C) :=
  {z | ∃ j, A.coord j = κ ∧ z ∈ A.act j ∧ l ∉ A.past j z}

theorem gather_eq (hA : A.Proper) (h : ∀ j z, z ∉ A.act j → w j z = 0) {j : ι}
    (hj : z ∈ A.act j) (hκ : A.coord j = κ) : gather A w κ z = w j z := by
  rw [gather, Finset.sum_eq_single j]
  · rw [ite_eq_left hκ]
  · intro i _ hi
    by_cases h1 : A.coord i = κ
    · rw [ite_eq_left h1]
      exact h i z fun h2 => hi (hA.unique h2 hj (h1.trans hκ.symm))
    · rw [ite_eq_right h1]
  · exact fun h => (h (Finset.mem_univ j)).elim

theorem measurableSet_before (hA : A.Proper) (κ l : I × C) : MeasurableSet (Before A κ l) := by
  have he : Before A κ l = ⋃ j, {z | A.coord j = κ ∧ z ∈ A.act j ∧ l ∉ A.past j z} := by
    ext z
    simp only [Before, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [he]
  refine MeasurableSet.iUnion fun j => ?_
  by_cases h : A.coord j = κ
  · simp only [h, true_and]
    exact (hA.measurable j).inter (hA.measurableSet_past j l).compl
  · simp only [h, false_and, Set.ofPred_false, MeasurableSet.empty]

private theorem before_first (hA : A.Proper) (h : z ∈ Before A κ l) (t : ℝ) :
    update z κ t ∈ Before A κ l := by
  obtain ⟨j, rfl, hj, hl⟩ := h
  have hf := hA.fresh j z hj
  exact ⟨j, rfl, (hA.act_update j z t).mpr hj, by rwa [hA.past_update hf]⟩

private theorem before_second (hA : A.Proper) (h : z ∈ Before A κ l) (t : ℝ) :
    update z l t ∈ Before A κ l := by
  obtain ⟨j, hκ, hj, hl⟩ := h
  exact ⟨j, hκ, (hA.act_update_of_notMem hl t).mpr hj, by rwa [hA.past_update hl]⟩

private theorem restore {O : Set (Table I C)} (h : ∀ z ∈ O, ∀ t, update z κ t ∈ O)
    (z : Table I C) (t : ℝ) : update z κ t ∈ O ↔ z ∈ O :=
  ⟨fun hz => by simpa using h _ hz (z κ), fun hz => h z hz t⟩

theorem before_total (hA : A.Proper) (h : z ∉ Before A κ l) : z ∈ Before A l κ := by
  obtain ⟨j, hj, hκ⟩ := hA.full z κ
  have h1 : l ∈ A.past j z := by
    by_contra h2
    exact h ⟨j, hκ, hj, h2⟩
  obtain ⟨i, hi, hz, hl⟩ := Scheme.mem_past.mp h1
  exact ⟨i, hl, hz, fun h2 => hA.fresh j z hj (hκ ▸ Scheme.past_mono hi.le z h2)⟩

private theorem gather_update (hA : A.Proper) (hw : Admissible A w w' w'') (hκ : κ ≠ l)
    (h : z ∈ Before A κ l) (t : ℝ) : gather A w κ (update z l t) = gather A w κ z ∧
      gather A w' κ (update z l t) = gather A w' κ z := by
  obtain ⟨j, hj, hz, hl⟩ := h
  have hz' := (hA.act_update_of_notMem hl t).mpr hz
  have h0 (j z) (h : z ∉ A.act j) := (hw.vanish j z h).1
  have h1 (j z) (h : z ∉ A.act j) := (hw.vanish j z h).2
  rw [gather_eq hA h0 hz' hj, gather_eq hA h0 hz hj, gather_eq hA h1 hz' hj,
    gather_eq hA h1 hz hj]
  have h2 := hw.known j z (update z l t) fun i hi => by
    refine (update_of_ne ?_ _ _).symm
    rintro rfl
    exact (Finset.mem_insert.mp hi).elim (fun h => hκ (hj.symm.trans h.symm)) hl
  exact ⟨h2.1.symm, h2.2.symm⟩

variable [Fintype I] [Fintype C]

omit [LinearOrder ι] [Fintype I] [Fintype C] in
private theorem smooth_gather {u u' : ι → Table I C → ℝ}
    (h : ∀ j, Smooth (A.coord j) (u j) (u' j)) (κ : I × C) :
    Smooth κ (gather A u κ) (gather A u' κ) :=
  Smooth.sum Finset.univ fun j _ => by
    by_cases hj : A.coord j = κ
    · simp only [hj, ite_true]
      exact hj ▸ h j
    · simp only [hj, ite_false]
      exact Smooth.const 0

variable {D : Data I C}

/-- (A) of Input.lean. -/
theorem square_bound (hD : D.Valid) : SquareBound D := by
  intro ι _ _ A hA w w' w'' hw
  have h0 (j z) (h : z ∉ A.act j) := (hw.vanish j z h).1
  have h1 (j z) (h : z ∉ A.act j) := (hw.vanish j z h).2
  have h := hD.square_le (w := gather A w) (w' := gather A w') (w'' := gather A w'')
    (smooth_gather hw.smooth) (smooth_gather hw.smooth') fun κ l hκ =>
      ⟨Before A κ l, measurableSet_before hA κ l, restore fun z hz => before_first hA hz,
        restore fun z hz => before_second hA hz, fun z hz => gather_update hA hw hκ hz,
        fun z hz => gather_update hA hw hκ.symm (before_total hA hz)⟩
  have h2 (z : Table I C) : ∑ κ, D.cost κ (gather A w κ) (gather A w' κ) z =
      ∑ j, D.cost (A.coord j) (w j) (w' j) z := by
    have h3 (κ : I × C) : D.cost κ (gather A w κ) (gather A w' κ) z =
        ∑ j, if A.coord j = κ then D.cost (A.coord j) (w j) (w' j) z else 0 := by
      obtain ⟨j, hj, hκ⟩ := hA.full z κ
      rw [Data.cost, gather_eq hA h0 hj hκ, gather_eq hA h1 hj hκ, Finset.sum_eq_single j]
      · rw [ite_eq_left hκ, hκ, Data.cost]
      · intro i _ hi
        by_cases h4 : A.coord i = κ
        · have h5 : z ∉ A.act i := fun h6 => hi (hA.unique h6 hj (h4.trans hκ.symm))
          rw [ite_eq_left h4, Data.cost, h0 i z h5, h1 i z h5]
          simp
        · rw [ite_eq_right h4]
      · exact fun h => (h (Finset.mem_univ j)).elim
    simp only [h3]
    rw [Finset.sum_comm]
    simp
  have h3 (z : Table I C) : ∑ κ, D.flux κ (gather A w κ) (gather A w' κ) z =
      readings D A w w' z := by
    have h4 (κ : I × C) : D.flux κ (gather A w κ) (gather A w' κ) z =
        ∑ j, if A.coord j = κ then D.flux (A.coord j) (w j) (w' j) z else 0 := by
      simp only [Data.flux, gather, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h5 : A.coord j = κ
      · simp only [h5, ite_true]
      · simp only [h5, ite_false, mul_zero, zero_mul, add_zero, neg_zero]
    simp only [h4]
    rw [Finset.sum_comm]
    simp [readings]
  have hc (j) : Tame (D.cost (A.coord j) (w j) (w' j)) :=
    hD.tame_cost (hw.smooth j).tame (hw.smooth j).tame'
  have hc' (κ) : Tame (D.cost κ (gather A w κ) (gather A w' κ)) :=
    hD.tame_cost (smooth_gather hw.smooth κ).tame (smooth_gather hw.smooth κ).tame'
  rw [← integral_finsetSum _ fun κ _ => (hc' κ).integrable hD] at h
  simp only [h2, h3] at h
  rwa [integral_finsetSum _ fun j _ => (hc j).integrable hD] at h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
