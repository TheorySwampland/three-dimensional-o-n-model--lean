module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Transfer
import Mathlib.Tactic.Abel

/-! The gradient costs at most the volume of one local support.
Refinement adds zero contributions and so preserves the vector in
the original Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Fisher Erase MeasureTheory Finset
open scoped Classical

variable {A : Type} {U W : Finset Site} (a d : A)
    (f g : (↥U → A) → ℝ)

theorem root_refine (h : U ⊆ W) (x : Site → A) :
    root a d (f ∘ project h) x = root a d f x := by
  have ht : term (f ∘ project h) = term f := rfl
  simp only [root,ht]
  symm
  refine sum_subset h fun z _ hz => ?_
  refine sub_eq_zero.mpr (congrArg f (funext fun u => ?_))
  exact (away a d (show -z+u.val ≠ 0 from fun he =>
    hz ((neg_add_eq_zero.mp he).symm ▸ u.property)) x).symm

theorem root_sub (x : Site → A) :
    root a d (f-g) x = root a d f x - root a d g x := by
  rw [root,root,root,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  simp only [change,term,Pi.sub_apply]
  abel

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q p : Letters A} {b : ℕ} {K : Channel b A} {κ : ℝ}

theorem vector_diff (q : Letters A) :
    vector a d (f-g) q = vector a d f q - vector a d g q := by
  rw [vector,vector,vector,Tests.expand_sub]
  exact congrArg ((Hilbert.tests q).expand _) (funext fun _ => root_sub a d f g _)

theorem vector_refine (hq : ∀ S x, 0 < entries q S x) (h : U ⊆ W) :
    vector a d (f ∘ project h) q = vector a d f q := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [vector_sub _ _ _ _ hq,error]
  simp [root_refine]

theorem vector_bound (hq : Homogeneous q) (hpos : ∀ S x, 0 < entries q S x)
    (hk : K.push p = q) (hκ : 0 < κ) (hf : Floor K κ) :
    ‖vector a d f q‖ ≤ U.card * ((1 + (Real.sqrt κ)⁻¹) * ‖(Hilbert.tests q).expand U f‖) := by
  rw [vector_sum]
  refine (norm_sum_le _ _).trans ?_
  have h (i : ↥U) :
      ‖(Hilbert.tests q).expand (offsets U) (change (toggle a d i) f ∘ copy i)‖ ≤
        (1 + (Real.sqrt κ)⁻¹) * ‖(Hilbert.tests q).expand U f‖ := by
    rw [copy_norm _ i hq hpos]
    exact change_norm a d i f hpos hk hκ hf
  exact (sum_le_sum fun i _ => h i).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
