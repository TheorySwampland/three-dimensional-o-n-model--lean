module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Input
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! The past of a step in a scheme, moderate.md, section 四. The past is itself known from
the coordinates which it contains, so it does not change with the coordinate which is read
next. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Scheme

open Function

variable {ι I C : Type} [Fintype ι] [LinearOrder ι] [DecidableEq I] [DecidableEq C]
  {A A' : Scheme ι I C} {i j : ι} {κ : I × C} {z z' : Table I C}

theorem mem_past : κ ∈ A.past j z ↔ ∃ i < j, z ∈ A.act i ∧ A.coord i = κ := by
  simp only [past, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

theorem past_mono (h : i ≤ j) (z : Table I C) : A.past i z ⊆ A.past j z := fun κ hκ => by
  obtain ⟨k, hk, h1⟩ := mem_past.mp hκ
  exact mem_past.mpr ⟨k, hk.trans_le h, h1⟩

theorem past_congr (h : ∀ i < j, A.coord i = A'.coord i ∧ A.act i = A'.act i) (z : Table I C) :
    A.past j z = A'.past j z := by
  ext κ
  simp only [mem_past]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [(h i hi).1, (h i hi).2]

theorem Proper.act_iff (hA : A.Proper) (h : ∀ κ ∈ A.past j z, z κ = z' κ) (hi : i ≤ j) :
    z ∈ A.act i ↔ z' ∈ A.act i := hA.known i z z' fun κ hκ => h κ (past_mono hi z hκ)

theorem Proper.past_eq (hA : A.Proper) (h : ∀ κ ∈ A.past j z, z κ = z' κ) :
    A.past j z' = A.past j z := by
  ext κ
  simp only [mem_past]
  exact exists_congr fun i => and_congr_right fun hi => and_congr_left' (hA.act_iff h hi.le).symm

theorem Proper.unique (hA : A.Proper) (hi : z ∈ A.act i) (hj : z ∈ A.act j)
    (h : A.coord i = A.coord j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hA.fresh j z hj (mem_past.mpr ⟨i, hij, hi, h⟩)).elim
  · exact hij
  · exact (hA.fresh i z hi (mem_past.mpr ⟨j, hij, hj, h.symm⟩)).elim

omit [Fintype ι] [LinearOrder ι] in
private theorem agree {S : Finset (I × C)} (hκ : κ ∉ S) (z : Table I C) (t : ℝ) :
    ∀ l ∈ S, z l = update z κ t l := fun _ hl =>
  (update_of_ne (ne_of_mem_of_not_mem hl hκ) _ _).symm

theorem Proper.act_update_of_notMem (hA : A.Proper) (h : κ ∉ A.past j z) (t : ℝ) :
    update z κ t ∈ A.act j ↔ z ∈ A.act j := (hA.known j _ _ (agree h z t)).symm

theorem Proper.past_update (hA : A.Proper) (h : κ ∉ A.past j z) (t : ℝ) :
    A.past j (update z κ t) = A.past j z := hA.past_eq (agree h z t)

/-- Whether a step reads does not depend on its own coordinate. -/
theorem Proper.act_update (hA : A.Proper) (j : ι) (z : Table I C) (t : ℝ) :
    update z (A.coord j) t ∈ A.act j ↔ z ∈ A.act j := by
  constructor
  · intro h
    have h1 := hA.act_update_of_notMem (hA.fresh j _ h) (z (A.coord j))
    rw [update_idem, update_eq_self] at h1
    exact h1.mpr h
  · exact fun h => (hA.act_update_of_notMem (hA.fresh j z h) t).mpr h

open Classical in
/-- The coordinates which are read by the steps in `s`. -/
def seen (A : Scheme ι I C) (s : Finset ι) (z : Table I C) : Finset (I × C) :=
  (s.filter fun i => z ∈ A.act i).image A.coord

omit [Fintype ι] [LinearOrder ι] in
theorem mem_seen {s : Finset ι} : κ ∈ A.seen s z ↔ ∃ i ∈ s, z ∈ A.act i ∧ A.coord i = κ := by
  simp only [seen, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem seen_before (A : Scheme ι I C) (j : ι) :
    A.seen (Finset.univ.filter (· < j)) = A.past j := by
  funext z
  ext κ
  simp only [mem_seen, mem_past, Finset.mem_filter, Finset.mem_univ, true_and]

omit [LinearOrder ι] in
theorem measurable_seen (h : ∀ j, MeasurableSet (A.act j)) (s : Finset ι) :
    @Measurable _ _ _ ⊤ (A.seen s) := by
  classical
  let f (z : Table I C) (i : ι) : Prop := z ∈ A.act i
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurableSet_setOfPred.mp (h i)
  let g (q : ι → Prop) : Finset (I × C) := (s.filter fun i => q i).image A.coord
  have hg : @Measurable _ _ _ ⊤ g := @Measurable.of_discrete _ _ _ ⊤ _ g
  have he : A.seen s = g ∘ f := by
    funext z
    ext κ
    simp only [mem_seen, g, f, comp_apply, Finset.mem_image, Finset.mem_filter, and_assoc]
  rw [he]
  exact @Measurable.comp _ _ _ _ _ ⊤ _ _ hg hf

omit [LinearOrder ι] in
/-- A reading chosen by the coordinates which have been read is measurable. -/
theorem measurable_seen_choice [Finite I] [Finite C] (h : ∀ j, MeasurableSet (A.act j))
    (s : Finset ι) {f : Finset (I × C) → Table I C → ℝ} (hf : ∀ S, Measurable (f S)) :
    Measurable fun z => f (A.seen s z) z := by
  let _ : MeasurableSpace (Finset (I × C)) := ⊤
  have : DiscreteMeasurableSpace (Finset (I × C)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have h1 : Measurable (uncurry f) := measurable_from_prod_countable_right hf
  exact h1.comp ((measurable_seen h s).prodMk measurable_id)

theorem Proper.measurable_past (hA : A.Proper) (j : ι) : @Measurable _ _ _ ⊤ (A.past j) := by
  rw [← seen_before]
  exact measurable_seen hA.measurable _

theorem Proper.measurableSet_past (hA : A.Proper) (j : ι) (κ : I × C) :
    MeasurableSet {z | κ ∈ A.past j z} :=
  hA.measurable_past j (MeasurableSpace.measurableSet_top (s := {S | κ ∈ S}))

theorem Proper.measurable_choice [Finite I] [Finite C] (hA : A.Proper) (j : ι)
    {f : Finset (I × C) → Table I C → ℝ} (hf : ∀ S, Measurable (f S)) :
    Measurable fun z => f (A.past j z) z := by
  simpa only [seen_before] using
    measurable_seen_choice hA.measurable (Finset.univ.filter (· < j)) hf

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Scheme
end
