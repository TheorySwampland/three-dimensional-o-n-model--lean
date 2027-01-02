module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Tangent

/-! A finite experiment uses exactly one changed factor, retaining the other factors in their original order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Finset PowerSeries WordJet Arm
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p q : X → Direction} {ι : Type} {s : Finset ι} {f : ι → X → Direction}

theorem tangent_sum (h : ∀ i ∈ s, Graded (f i)) (x y : X) :
    tangent (fun z => ∑ i ∈ s, f i z) x y = ∑ i ∈ s, tangent (f i) x y := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,tangent_const]
  | @insert i s hi ih =>
    have h' (j) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    rw [tangent_add (h i (mem_insert_self _ _)) (Graded.sum h'),ih h']

theorem tangent_prod (h : ∀ i ∈ s, Graded (f i)) (x y : X) :
    tangent (fun z => ∏ i ∈ s, f i z) x y =
      ∑ i ∈ s, tangent (f i) x y * ∏ j ∈ s.erase i, f j x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,prod_empty,tangent_const]
  | @insert i s hi ih =>
    have h' (j) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    simp only [prod_insert hi,sum_insert hi,erase_insert hi]
    rw [tangent_mul (h i (mem_insert_self _ _)) (Graded.prod h'),ih h',mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    have he : (insert i s).erase j = insert i (s.erase j) := by
      ext a
      by_cases h : a = i
      · simp [h,hij]
      simp [h]
    rw [he,prod_insert (show i ∉ s.erase j from fun h => hi (mem_of_mem_erase h)),mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
