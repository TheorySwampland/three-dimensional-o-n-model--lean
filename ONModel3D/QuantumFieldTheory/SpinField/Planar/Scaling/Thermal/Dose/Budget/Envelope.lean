module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar.Envelope

/-! The radius r is fixed during the argument. Ages are counted in
doublings from the current radius. The capped version assigns every
radius below the initial scale the age of that scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget

open MeasureTheory Stress.Fixed
open Scalar (size Test)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {r n i j : ℕ} {B : ℝ}

def Envelope (ν : ProbabilityMeasure (SpinConfiguration 2)) (r n : ℕ)
    (F : Observable) (B : ℝ) : Prop :=
  ∀ j, r ≤ j → j ≤ n → ∀ k : ℕ, n ≤ 2^k*j → size ν j F ≤ weight k * B

def Capped (ν : ProbabilityMeasure (SpinConfiguration 2)) (r n i : ℕ)
    (F : Observable) (B : ℝ) : Prop :=
  ∀ j, r ≤ j → j ≤ n → ∀ k ≤ i, n ≤ 2^k*j ∨ k=i →
    size ν j F ≤ weight k * price B i

def Eliminates (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ε > (0:ℝ), ∃ K > 0, ∀ r ≥ 2, ∀ n ≥ K*r, ∀ F : Observable, Test ν r F →
    Scalar.meter ν n F = 0 → ∀ B ≥ (0:ℝ), Envelope ν r n F B →
      ∀ j, n ≤ j → j ≤ 2*n → size ν j F ≤ ε * B

theorem Capped.envelope (h : Capped ν r n i F B) (hB : 0 ≤ B) :
    Envelope ν r n F (price B i) := by
  intro j hj hj' k hk
  rcases le_total k i with hi | hi
  · exact h _ hj hj' k hi (.inl hk)
  exact (h _ hj hj' i le_rfl (.inr rfl)).trans
    (mul_le_mul_of_nonneg_right (weight_mono hi) (price_nonneg hB _))

/-- The age of an older radius drops by exactly one when measured
at the preceding stage, including at the cap. -/
theorem older {k : ℕ} (hn : 0 < n) (hj : j ≤ n) (hk : k ≤ i+1)
    (hs : 2*n ≤ 2^k*j ∨ k = i+1) :
    ∃ l ≤ i, k = l+1 ∧ (n ≤ 2^l*j ∨ l = i) := by
  cases k with
  | zero => simp only [pow_zero,one_mul] at hs; omega
  | succ l =>
    rw [pow_succ',mul_assoc] at hs
    exact ⟨l,by omega,rfl,by omega⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget
end
