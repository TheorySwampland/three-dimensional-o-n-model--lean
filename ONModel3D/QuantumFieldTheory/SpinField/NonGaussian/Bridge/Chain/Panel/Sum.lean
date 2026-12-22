module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Dose

/-! Sum over the positions in a fixed finite list of windows. Inactive coordinates carry the uniform law so every restriction has the same indexing type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
  {W : J → I → ℝ} {U S : Finset J} {q r : I → ℝ}

def weight (W : J → I → ℝ) (S : Finset J) (j : J) (x : I) :=
  if j ∈ S then W j x else (Fintype.card I:ℝ)⁻¹

def average (W : J → I → ℝ) (S : Finset J) (F : (J → I) → ℝ) :=
  ∑ Y : J → I, (∏ j, weight W S j (Y j)) * F Y

omit [Fintype J] [Nonempty I] in
theorem weight_nonneg (h : 0 ≤ W) (S : Finset J) (j : J) (x : I) : 0 ≤ weight W S j x := by
  unfold weight
  split
  · exact h j x
  positivity

omit [Nonempty I] in
theorem average_mono (h : 0 ≤ W) (S : Finset J) {F H : (J → I) → ℝ} (he : ∀ Y, F Y ≤ H Y) :
    average W S F ≤ average W S H := Finset.sum_le_sum fun Y _ =>
  mul_le_mul_of_nonneg_left (he Y) (Finset.prod_nonneg fun j _ => weight_nonneg h S j _)

omit [Nonempty I] in
theorem average_nonneg (h : 0 ≤ W) (S : Finset J) {F : (J → I) → ℝ} (he : ∀ Y, 0 ≤ F Y) :
    0 ≤ average W S F := Finset.sum_nonneg fun Y _ =>
  mul_nonneg (Finset.prod_nonneg fun j _ => weight_nonneg h S j _) (he Y)

theorem average_empty (W : J → I → ℝ) (c : ℝ) : average W ∅ (fun _ => c) = c := by
  rw [average,← Finset.sum_mul,← Fintype.prod_sum (fun j => weight W ∅ j)]
  simp [weight,Fintype.card_ne_zero]

omit [Nonempty I] in
theorem factor (S : Finset J) (G : J → I → ℝ) (F : (J → I) → ℝ)
    (hi : ∀ Y Y' : J → I, (∀ j, j ∉ S → Y j = Y' j) → F Y = F Y')
    (x : I) :
    (∑ Y : J → I, (∏ j ∈ S, G j (Y j)) * F Y) =
      (∏ j ∈ S, ∑ i, G j i) * ∑ Z : {j // j ∉ S} → I,
        F ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => I)).symm (fun _ => x,Z)) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => I)
  rw [← e.symm.sum_comp (fun Y : J → I => (∏ j ∈ S, G j (Y j)) * F Y),
    Fintype.sum_prod_type]
  have he : (∏ j ∈ S, ∑ i, G j i) = ∑ A : S → I, ∏ j : S, G j (A j) := by
    rw [← Fintype.prod_sum (fun j : S => G j)]
    exact (Finset.prod_attach S (fun j => ∑ i, G j i)).symm
  rw [he,Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => congrArg₂ (· * ·) ?_ ?_
  · rw [← Finset.prod_attach S (fun j => G j (e.symm (A,Z) j))]
    exact Finset.prod_congr rfl fun j _ => by simp [e,j.property]
  exact hi _ _ fun j hj => by simp [e,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel
end
