module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Swap

/-! On the difference window the root derivative is a sum of
translates of the individual coordinate changes. Each translate
keeps the original second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Fisher Erase MeasureTheory Finset
open scoped Classical

variable {A : Type} {U : Finset Site} (a d : A) (f : (↥U → A) → ℝ)

def copy (i : ↥U) (x : ↥(offsets U) → A) (j : ↥U) :=
  x ⟨-i.val+j.val,mem_insert.mpr (Or.inr (mem_image.mpr
    ⟨(j.val,i.val),mem_product.mpr ⟨j.property,i.property⟩,by rw [sub_eq_add_neg,add_comm]⟩))⟩

theorem copy_toggle (i : ↥U) (x : Site → A) :
    U.restrict (shift (-i.val) (toggle a d 0 x)) =
      toggle a d i (U.restrict (shift (-i.val) x)) := by
  funext j
  change toggle a d 0 x (-i.val+j.val) = _
  by_cases hj : j = i
  · subst j
    rw [at_site]
    change _ = Equiv.swap a d (x (-i.val+i.val))
    rw [neg_add_cancel,at_site]
  rw [away a d hj,away a d (show -i.val+j.val ≠ 0 from
    fun he => hj (Subtype.ext (neg_add_eq_zero.mp he).symm))]
  rfl

theorem split (x : ↥(offsets U) → A) :
    finiteRoot a d f x = ∑ i : ↥U, change (toggle a d i) f (copy i x) := by
  let y := fun k : Site => if hk : k ∈ offsets U then x ⟨k,hk⟩ else a
  have he : (offsets U).restrict y = x := funext fun k => dite_eq_left k.property
  rw [← he,root_restrict,root,← sum_attach U,attach_eq_univ]
  refine sum_congr rfl fun i _ => ?_
  rw [change,term,term,copy_toggle]
  rfl

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

theorem copy_norm (i : ↥U) (hq : Homogeneous q) (hp : ∀ S x, 0 < entries q S x) :
    ‖(Hilbert.tests q).expand (offsets U) (f ∘ copy i)‖ =
      ‖(Hilbert.tests q).expand U f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [test_sq hp,test_sq hp]
  let g := fun x : Site → A => (f (U.restrict x))^2
  have hm : Measurable g := ((measurable_of_finite f).comp (measurable_restrict U)).pow_const _
  have hs : q.toMeasure.map (shift (-i.val)) = q.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hq (-i.val))
  change ∫ x, g (shift (-i.val) x) ∂q.toMeasure = _
  rw [← integral_map (measurable_shift (-i.val)).aemeasurable hm.aestronglyMeasurable,hs]

theorem vector_sum :
    vector a d f q =
      ∑ i : ↥U, (Hilbert.tests q).expand (offsets U) (change (toggle a d i) f ∘ copy i) := by
  unfold vector Tests.expand
  simp_rw [split,sum_smul]
  rw [sum_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
