module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Mass.Crossing
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Positivity

/-! The retained masses obtained by integrating over unnormalized
histories are extended nonnegative reals. The endpoint estimates imply
all finiteness and strict positivity needed in the logarithmic argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

open scoped ENNReal

variable {X : ℕ → ℝ} {M : ℕ → ℝ≥0∞} {η c τ A B U D δ : ℝ}
  {I V k₀ k J N : ℕ} {L : List Segment}

theorem retained_toReal {P Q : ℝ≥0∞} {r : ℝ} (hP : P ≠ ∞) (hr : 0 ≤ r)
    (h : Q ≤ ENNReal.ofReal r * P) : Q.toReal ≤ r * P.toReal := by
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP) h).trans_eq
    (ENNReal.toReal_ofReal_mul _ _ hr)

/-- Input format of retention estimates after averaging over old histories.
The first crossing gives a positive last mass, and the initial box bound
keeps all intermediate masses finite. Both conclusions concern the same M. -/
theorem mass_bounds_of_ennreal (hX : ∀ n, 0 < X n)
    (hL : Admissible (dyadicLog X) η k₀ k J N L)
    (hdec : ∀ i < L.length, M (i + 1) ≤ M i)
    (hA : 0 < A) (hB : 0 < B) (hU : 0 < U)
    (hin : M 0 ≤ ENNReal.ofReal (A * X (2 ^ N)))
    (hout : ENNReal.ofReal ((2 : ℝ) ^ N / U) ≤ ENNReal.ofReal B * M L.length)
    (hwave : U ≤ Real.exp (D * δ * longCount L + D / (k₀ : ℝ) ^ 2 * shortCount L))
    (hshort : ∀ (i : ℕ) (hi : i < L.length), I ≤ i → V ≤ L[i].v → L[i].long = false →
      M (i + 1) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-c)) * M i)
    (hlong : ∀ (i : ℕ) (hi : i < L.length), I ≤ i → V ≤ L[i].v → L[i].long = true →
      M (i + 1) ≤ ENNReal.ofReal ((2 : ℝ) ^ (τ * k) *
        Real.sqrt (X (2 ^ L[i].u) / X (2 ^ L[i].v))) * M i) :
    MassBounds (dyadicLog X) c τ I V L (fun i => (M i).toReal) ∧
      -Real.logb 2 ((M L.length).toReal / (M 0).toReal) ≤ dyadicLog X N - N +
        D / Real.log 2 * δ * longCount L + D / Real.log 2 / (k₀ : ℝ) ^ 2 * shortCount L +
        (Real.logb 2 A + Real.logb 2 B) := by
  have hf : ∀ i ≤ L.length, M i ≠ ∞ := by
    intro i hi
    induction i with
    | zero => exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hin
    | succ i ih => exact ne_top_of_le_ne_top (ih (Nat.le_of_succ_le hi)) (hdec i hi)
  have hi := ENNReal.toReal_le_of_le_ofReal (mul_pos hA (hX _)).le hin
  have ho := retained_toReal (hf _ le_rfl) hB.le hout
  have hr : 0 < (2 : ℝ) ^ N / U := by positivity
  rw [ENNReal.toReal_ofReal hr.le] at ho
  have hp := pos_of_mul_pos_right (hr.trans_le ho) hB.le
  have hm : MassBounds (dyadicLog X) c τ I V L (fun i => (M i).toReal) :=
    MassBounds.of_retained hX hL
      (fun i hi => ENNReal.toReal_mono (hf i hi.le) (hdec i hi)) hp
      (fun i hi hI hV h => retained_toReal (hf i hi.le) (by positivity) (hshort i hi hI hV h))
      (fun i hi hI hV h => retained_toReal (hf i hi.le) (by positivity) (hlong i hi hI hV h))
  exact ⟨hm, hm.upper_of_crossing hX hA hB hU hi ho hwave⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
