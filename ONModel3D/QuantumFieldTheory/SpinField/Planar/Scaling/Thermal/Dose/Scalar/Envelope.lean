module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar.Bound

/-! The weighted family of wall norms and the null-test estimate of
the thermal line argument. A null test has exactly zero pairing with
the heat bond at distance 20n. The starting radius is held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar

open Critical MeasureTheory NonGaussian Stress.Fixed

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {j r n : ℕ} {α B : ℝ}

def weight (α : ℝ) (j n : ℕ) : ℝ := ((j:ℝ)/n)^α

theorem weight_nonneg (α : ℝ) (j n : ℕ) : 0 ≤ weight α j n :=
  Real.rpow_nonneg (by positivity) _

theorem weight_one (ha : 0 < α) (hj : j ≤ n) : weight α j n ≤ 1 :=
  Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (Nat.cast_le.mpr hj) (by positivity)) ha.le

theorem weight_double (α : ℝ) (j n : ℕ) :
    weight α j (2*n) = ((1:ℝ)/2)^α * weight α j n := by
  unfold weight
  rw [← Real.mul_rpow (by norm_num) (by positivity),Nat.cast_mul,Nat.cast_two]
  congr 1
  ring

def Envelope (ν : ProbabilityMeasure (SpinConfiguration 2)) (α : ℝ) (r n : ℕ)
    (F : Observable) (B : ℝ) : Prop :=
  ∀ j, r ≤ j → j ≤ n → weight α j n * size ν j F ≤ B

/-- The single cancellation input (2) in the thermal line argument.
The error can be chosen before any support radius or observable. -/
def Eliminates (ν : ProbabilityMeasure (SpinConfiguration 2)) (α : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ K > 0, ∀ r ≥ 2, ∀ n ≥ K*r, ∀ F : Observable, Test ν r F →
    meter ν n F = 0 → ∀ B ≥ (0:ℝ), Envelope ν α r n F B →
      ∀ j, n ≤ j → j ≤ 2*n → size ν j F ≤ ε * B

theorem remove_size (h : IsBoundedObservable F) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (a : ℝ) (n : ℕ) :
    size ν n (remove ν a F) ≤ size ν n F + |a| * size ν n (reference ν) := by
  rw [remove,sub_eq_add_neg,← neg_smul,size,size,size]
  have he := prediction_add_le h ((reference_bounded ν).smul (-a)) n
  rw [prediction_smul,abs_neg] at he
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right he (Unit.p_nonneg ..)

theorem rebase (h : IsBoundedObservable F) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (a b : ℝ) (n : ℕ) :
    size ν n (remove ν b F) ≤ size ν n (remove ν a F) +
      |b-a| * size ν n (reference ν) := by
  have ha : IsBoundedObservable (remove ν a F) := by
    rw [remove,sub_eq_add_neg,← neg_smul]
    exact h.add ((reference_bounded ν).smul _)
  have he : remove ν (b-a) (remove ν a F) = remove ν b F := by
    rw [remove,remove,remove,sub_smul]
    abel
  exact he ▸ remove_size ha ν (b-a) n

theorem restore (h : IsBoundedObservable F) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (a : ℝ) (n : ℕ) :
    size ν n F ≤ size ν n (remove ν a F) + |a| * size ν n (reference ν) := by
  simpa only [zero_sub,abs_neg,show remove ν 0 F = F by simp [remove]] using
    rebase h ν a 0 n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar
end
