module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Product

/-! The graded scalar readings are closed under the sums and products
used in a finite observation, a cut expansion, and a determinant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Module Meet.Weight WordJet PowerSeries Finset
open Selection.Path.Series

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
    {p q : X → Direction} {ι : Type*} {s : Finset ι} {f : ι → X → Direction}

namespace Graded

theorem constant (a : ℝ) : Graded (fun _ : X => C a) := by
  intro k
  cases k with
  | zero =>
    refine ⟨ContinuousMultilinearMap.constOfIsEmpty ℝ _ a,fun x => ?_⟩
    simp
  | succ k =>
    exact ⟨0,fun x => by simp⟩

theorem zero : Graded (fun _ : X => 0) := by
  simpa only [map_zero] using (constant (X := X) 0)

theorem one : Graded (fun _ : X => 1) := by
  simpa only [map_one] using (constant (X := X) 1)

theorem add (h : Graded p) (g : Graded q) : Graded (fun x => p x + q x) := by
  intro k
  obtain ⟨u,hu⟩ := h k
  obtain ⟨v,hv⟩ := g k
  refine ⟨u+v,fun x => ?_⟩
  change u (fun _ => x) + v (fun _ => x) = _
  rw [hu,hv,map_add]

theorem sub (h : Graded p) (g : Graded q) : Graded (fun x => p x - q x) := by
  intro k
  obtain ⟨u,hu⟩ := h k
  obtain ⟨v,hv⟩ := g k
  refine ⟨u-v,fun x => ?_⟩
  change u (fun _ => x) - v (fun _ => x) = _
  rw [hu,hv,map_sub]

theorem mul (h : Graded p) (g : Graded q) : Graded (fun x => p x * q x) := by
  classical
  choose u hu using h
  choose v hv using g
  let P : Family Unit X ℝ := fun _ => u
  let Q : Family Unit X ℝ := fun _ => v
  let B := ContinuousLinearMap.mul ℝ ℝ
  refine fun k => ⟨product B P Q () k,fun x => ?_⟩
  rw [Selection.Path.Series.diag,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ => ?_
  rw [← hu i x,← hv _ x]
  rfl

theorem pow (h : Graded p) (n : ℕ) : Graded (fun x => (p x)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (X := X))
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem sum (h : ∀ i ∈ s, Graded (f i)) : Graded (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (X := X))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert.mpr (Or.inr hj)))

theorem prod (h : ∀ i ∈ s, Graded (f i)) : Graded (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using (one (X := X))
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert.mpr (Or.inr hj)))

/-- The mass of a graded series is unchanged by the direction. -/
theorem fixed (h : Graded p) (x : X) :
    constantCoeff (p x) = constantCoeff (p 0) := by
  obtain ⟨u,hu⟩ := h 0
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,← hu,← hu]
  exact congrArg u (Subsingleton.elim _ _)

end Graded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
