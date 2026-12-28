module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Unit

/-! Put gradients of different finite windows in one Hilbert space.
The approximation expense in the bulk bound is exactly the squared
distance of these vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Fisher MeasureTheory Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {U W : Finset Site} (a d : A) (f : (↥U → A) → ℝ) (g : (↥W → A) → ℝ)
    {q : Letters A}

def vector (q : Letters A) := (Hilbert.tests q).expand (offsets U) (finiteRoot a d f)

variable (hq : ∀ B x, 0 < entries q B x)

include hq

theorem vector_sq : ‖vector a d f q‖ ^ 2 = density a d f q :=
  (Hilbert.sample q hq).norm_expand _ _

theorem test_sq (f : (↥U → A) → ℝ) :
    ‖(Hilbert.tests q).expand U f‖ ^ 2 =
      ∫ x, (f (U.restrict x))^2 ∂q.toMeasure :=
  ((Hilbert.sample q hq).norm_expand U f).trans (cylinder q (fun x => (f x)^2)).symm

theorem vector_sub :
    ‖vector a d f q - vector a d g q‖ ^ 2 = error a d f g q := by
  let D := offsets U ∪ offsets W
  have hU : offsets U ⊆ D := subset_union_left
  have hW : offsets W ⊆ D := subset_union_right
  rw [vector,vector,Tests.expand_refine _ hU,Tests.expand_refine _ hW,
    Tests.expand_sub,test_sq hq,error]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (finiteRoot a d f ((offsets U).restrict x) -
    finiteRoot a d g ((offsets W).restrict x))^2 = _
  rw [root_restrict,root_restrict]

theorem vector_eq_zero :
    vector a d f q = 0 ↔ ∀ x, root a d f x = 0 := by
  constructor
  · intro h x
    by_contra he
    have hp := positive a d f hq he
    rw [← vector_sq a d f hq,h,norm_zero] at hp
    simp at hp
  intro hz
  have hh := vector_sq a d f hq
  rw [density_eq] at hh
  simpa [hz] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
