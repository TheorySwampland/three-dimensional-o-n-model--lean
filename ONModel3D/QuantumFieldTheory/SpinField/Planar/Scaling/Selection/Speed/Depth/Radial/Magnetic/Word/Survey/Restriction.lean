module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Ancestor

/-! A comparison on the entire inner box remains valid after any extra finite randomization shared by the two laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Filter Finset WordJet PowerSeries
open Meet (window)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {N k r s : ℕ} {q : Letters A} {U : Reference.Expansion ℕ A X} {x : X}
    {δ : ℝ} {W : Sheet N A → Direction} {P : ↥(box N) → Sheet N A → Direction}
    {Y : Type} [Fintype Y]

theorem Projects.kernel (h : Projects q U s x k N δ W P) {d : ℕ} (hd : d ≤ k)
    (F : (↥(box (2*N)) → A) → Y → ℝ)
    (hp : ∀ y z, 0 ≤ F y z) (hm : ∀ y, ∑ z, F y z ≤ 1) :
    ∑ z, |(∑ y, F y z * U (box (2*N)) y s d (fun _ => x)) -
      ∑ y, entries q (box (4*N)) y * F (innerSheet N y) z *
        coeff d (W y * WordJet.Shield.density univ P y)| ≤ δ := by
  let E := fun z => (∑ y, F y z * U (box (2*N)) y s d (fun _ => x)) -
    ∑ y, entries q (box (4*N)) y * F (innerSheet N y) z *
      coeff d (W y * WordJet.Shield.density univ P y)
  let a := fun z => if 0 ≤ E z then (1:ℝ) else -1
  let f := fun y => ∑ z, a z * F y z
  have hf (y) : |f y| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) (hm y))
    intro z _
    rw [abs_mul,abs_of_nonneg (hp y z)]
    simp only [a]
    split <;> simp
  have ht := (le_abs_self _).trans (h d hd f hf)
  refine le_trans (le_of_eq ?_) ht
  have he (z) : |E z| = a z * E z := by
    unfold a
    split
    · next hz => rw [abs_of_nonneg hz,one_mul]
    · next hz => rw [abs_of_neg (lt_of_not_ge hz),neg_one_mul]
  change (∑ z, |E z|) = _
  simp_rw [he]
  simp only [E,mul_sub,sum_sub_distrib,mul_sum,f,sum_mul]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
