module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AxisPowers
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WickBound

/-! One pair of orthogonal axes suffices. Differentiate a power under
the common rotation and then use negative association of the two
coordinate products. Iteration gives the Gaussian coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem OppositeAxes.step (h : OppositeAxes ν i j) (hs : IsSpinSymmetric ν) (hij : i ≠ j)
    (S : Finset Site) (c : Site → ℝ) (hc : ∀ x ∈ S, 0 ≤ c x) (n : ℕ) :
    (∫ η, weightedSpin S c η i ^ (n+2) ∂ν.toMeasure) ≤
      ((n:ℝ)+1) * ((∫ η, weightedSpin S c η i ^ n ∂ν.toMeasure) *
        (∫ η, weightedSpin S c η i ^ 2 ∂ν.toMeasure)) := by
  rw [hs.ward_power hij]
  have h2 := hs.swap_integral S c j i (g := fun x => x^2) (by fun_prop)
  have hh := h.powers S c hc n 2
  rw [h2] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

private theorem wick_step_coefficient (k : ℕ) (a : ℝ) :
    (((2*k:ℕ):ℝ)+1) * ((((2*k).factorial:ℝ) / (2^k * k.factorial) * a^k) * a) =
      ((2*(k+1)).factorial:ℝ) / (2^(k+1) * (k+1).factorial) * a^(k+1) := by
  rw [Nat.mul_succ,Nat.factorial_succ,Nat.factorial_succ (2*k),Nat.factorial_succ k,
    pow_succ (2:ℝ),pow_succ a]
  push_cast
  field_simp
  ring

theorem OppositeAxes.wick (h : OppositeAxes ν i j) (hs : IsSpinSymmetric ν) (hij : i ≠ j)
    (S : Finset Site) (c : Site → ℝ) (hc : ∀ x ∈ S, 0 ≤ c x) (k : ℕ) :
    (∫ η, weightedSpin S c η i ^ (2*k) ∂ν.toMeasure) ≤
      ((2*k).factorial:ℝ) / (2^k * k.factorial) *
        (∫ η, weightedSpin S c η i ^ 2 ∂ν.toMeasure)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 0 ≤ ∫ η, weightedSpin S c η i ^ 2 ∂ν.toMeasure :=
      integral_nonneg fun _ => sq_nonneg _
    exact (h.step hs hij S c hc (2*k)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih h2)
        (by positivity : 0 ≤ ((2*k:ℕ):ℝ)+1)).trans_eq (wick_step_coefficient k _))

theorem OppositeAxes.pressure (h : OppositeAxes ν i j) (hij : i ≠ j)
    (hν : IsCriticalSpinState ν) (hp : HasPositiveSpinMoments ν) : HasComponentPressure ν := by
  apply componentPressure_of_wick hν hp
  intro l S c hc k
  have hswap (n : ℕ) := hν.symmetric.swap_integral S c l i (g := fun x => x^n) (by fun_prop)
  rw [hswap (2*k),hswap 2]
  exact h.wick hν.symmetric hij S c hc k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
