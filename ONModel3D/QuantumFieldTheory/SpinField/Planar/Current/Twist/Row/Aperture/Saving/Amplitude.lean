module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Failure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading

/-! The independent clear contribution is bounded by the common
two-pair reading and one rejected first pair. The latter is charged
against a single time mark on the unrestricted second bridge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Bridge Bridge.Chain MeasureTheory
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {D H : I → Prop} {T : Test I} {x y : I} {U V : I × I}

theorem total (hT : Local D T)
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2}) :
    clear g D H (fun _ _ _ => True) x y U V ≤ common g D H T x y U V +
      failure g D H T x U *
        ∑' w, Marked.read g 1 V.1 V.2 (fun q => ENNReal.ofReal (1-q y)) w := by
  rw [clear_add g ht]
  refine add_le_add (lower g hT) ((failure_product g ht).trans ?_)
  have h := two_restore_le g zero_le_one D (y,y) 0 (pair V)
  simp only [zero_add] at h
  rw [Cut.double g y V] at h
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [failure,mul_left_comm,← mul_assoc]

/-- The cost of all rejections is bounded by a single ordinary
time mark with the two choices of assignment on either bridge. -/
theorem failure_le (D H : I → Prop) (T : Test I) (x : I) (U : I × I) :
    failure g D H T x U ≤ 4 *
      ∑' w, Marked.read g 1 U.1 U.2 (fun q => ENNReal.ofReal (1-q x)) w := by
  have hh : missed g D H T x U ≤ read g 1 (pair (x,x)) (pair U) := by
    have h₁ := two_restore_le g zero_le_one D (x,x) 0 (pair U)
    simp only [zero_add] at h₁
    refine le_trans ?_ h₁
    unfold missed
    apply two_mono g zero_le_one
    intro z _ _ _ p hp
    have h₂ := two_restore_le g hp.1 H z 0 (pair U)
    simp only [zero_add] at h₂
    refine le_trans ?_ h₂
    unfold rejected
    apply two_mono g hp.1
    intro a _ r _ s _
    split
    · exact bot_le
    exact le_rfl
  rw [Cut.double g x U] at hh
  refine (mul_le_mul_right hh 2).trans_eq ?_
  rw [← mul_assoc]
  norm_num

theorem separated_total {N : ℕ} (g : Bridge.Graph (Cell N) E)
    {c : Site} {L r S m : ℝ} {x y : Cell N} {U V : Cell N × Cell N} (hl : L ≤ r) :
    clear g (ball c L) (ball c S) (fun _ _ _ => True) x y U V ≤
      common g (ball c L) (ball c S) (separated c r S m) x y U V +
      failure g (ball c L) (ball c S) (separated c r S m) x U *
        ∑' w, Marked.read g 1 V.1 V.2 (fun q => ENNReal.ofReal (1-q y)) w :=
  total g (fun _ _ _ _ hv h => separated_mul hl hv h) measurable_separated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
