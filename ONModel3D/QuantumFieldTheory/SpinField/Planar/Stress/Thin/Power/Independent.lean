module

public import Mathlib.Logic.Function.DependsOn

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph

/-! # Factorization of the first harmonic for independent blocks -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power


open MeasureTheory StatisticalMechanics PhaseDiagram XY LayerBridge.Twist

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
  {q : E → Charge I} {J L : E → ℝ} {A B : Finset I} {i j : I}

omit [Fintype I] [DecidableEq I] in
private theorem split_weight (q : E → Charge I) (J L : E → ℝ) (z : I → Circle) :
    angleWeight q (J+L) 1 z = angleWeight q J 1 z * angleWeight q L 1 z := by
  simp only [angleWeight,Pi.add_apply, add_mul, Finset.sum_add_distrib, Real.exp_add]

private theorem split_integral (hd : Disjoint A B)
    (hA : DependsOn (angleWeight q J 1) (A : Set I))
    (hB : DependsOn (angleWeight q L 1) (B : Set I)) (hi : i ∈ A) (hj : j ∈ B)
    {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ z, (f (z i) * angleWeight q J 1 z) * (g (z j) * angleWeight q L 1 z) ∂product I) =
      (∫ z, f (z i) * angleWeight q J 1 z ∂product I) *
        ∫ z, g (z j) * angleWeight q L 1 z ∂product I := by
  refine integral_independent hd
    ((hf.comp (continuous_apply i)).mul (continuous_angleWeight q J 1))
    ((hg.comp (continuous_apply j)).mul (continuous_angleWeight q L 1)) ?_ ?_
  · intro z w he
    exact congrArg₂ (· * ·) (congrArg f (he i hi)) (hA he)
  · intro z w he
    exact congrArg₂ (· * ·) (congrArg g (he j hj)) (hB he)

private theorem split_partition (hd : Disjoint A B)
    (hA : DependsOn (angleWeight q J 1) (A : Set I))
    (hB : DependsOn (angleWeight q L 1) (B : Set I)) :
    partition q (J+L) 1 = partition q J 1 * partition q L 1 := by
  simp only [partition, split_weight]
  exact integral_independent hd (continuous_angleWeight q J 1) (continuous_angleWeight q L 1)
    (fun _ _ h => hA h) (fun _ _ h => hB h)

private theorem split_single (hd : Disjoint A B)
    (hA : DependsOn (angleWeight q J 1) (A : Set I))
    (hB : DependsOn (angleWeight q L 1) (B : Set I)) (hi : i ∈ A) :
    coefficient q (J+L) (evaluation i) = coefficient q J (evaluation i) * partition q L 1 := by
  simp only [coefficient, partition, split_weight, ← mul_assoc]
  refine integral_independent hd
    ((continuous_re.comp (continuous_apply i)).mul (continuous_angleWeight q J 1))
    (continuous_angleWeight q L 1) ?_ (fun _ _ h => hB h)
  intro z w he
  exact congrArg₂ (· * ·) (congrArg re (he i hi)) (hA he)

private theorem split_pair (hd : Disjoint A B)
    (hA : DependsOn (angleWeight q J 1) (A : Set I))
    (hB : DependsOn (angleWeight q L 1) (B : Set I)) (hi : i ∈ A) (hj : j ∈ B) :
    coefficient q (J+L) (evaluation i / evaluation j) =
      coefficient q J (evaluation i) * coefficient q L (evaluation j) := by
  have he (z : I → Circle) : re ((evaluation i / evaluation j) z) * angleWeight q (J+L) 1 z =
      (re (z i) * angleWeight q J 1 z) * (re (z j) * angleWeight q L 1 z) +
      (im (z i) * angleWeight q J 1 z) * (im (z j) * angleWeight q L 1 z) := by
    change re (z i / z j) * _ = _
    rw [real_div,split_weight]
    ring
  have hI {f : Circle → ℝ} (hf : Continuous f) :
      Integrable (fun z => (f (z i) * angleWeight q J 1 z) * (f (z j) * angleWeight q L 1 z))
        (product I) :=
    (((hf.comp (continuous_apply i)).mul (continuous_angleWeight q J 1)).mul
      ((hf.comp (continuous_apply j)).mul (continuous_angleWeight q L 1))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [coefficient]
  simp only [he]
  rw [integral_add (hI continuous_re) (hI continuous_im),
    split_integral hd hA hB hi hj continuous_re continuous_re,
    split_integral hd hA hB hi hj continuous_im continuous_im,
    show (∫ z, im (z i) * angleWeight q J 1 z ∂product I) = 0 from
      imaginary_zero q J (evaluation i),zero_mul,add_zero]
  rfl

/-- The first harmonic across two disjoint sets of variables factors into
the two real one-point means. The imaginary terms vanish under inversion. -/
theorem independent_harmonic (hd : Disjoint A B)
    (hA : DependsOn (angleWeight q J 1) (A : Set I))
    (hB : DependsOn (angleWeight q L 1) (B : Set I)) (hi : i ∈ A) (hj : j ∈ B) :
    fourier q (J+L) (evaluation i / evaluation j) =
      fourier q (J+L) (evaluation i) * fourier q (J+L) (evaluation j) := by
  unfold fourier
  have hs := split_single hd.symm hB hA hj
  rw [add_comm L J] at hs
  rw [split_partition hd hA hB, split_pair hd hA hB hi hj,
    split_single hd hA hB hi, hs]
  have hJ := (partition_pos q J 1).ne'
  have hL := (partition_pos q L 1).ne'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power
end
