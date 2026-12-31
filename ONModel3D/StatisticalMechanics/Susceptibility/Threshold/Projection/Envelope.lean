module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Definition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The dyadic records control all intermediate radii. Keeping the starting
radius explicit accommodates a moving inner window and the quarter-radius
convention in the thermal projection estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

variable {ν : State} {X : C(SpinConfiguration 2, ℝ)} {ζ A s r : ℝ} {k : ℕ}

/-- The last dyadic radius does not exceed the observation radius. -/
theorem bracket (hs : 0 < s) (hl : s ≤ r) (hu : r ≤ (2:ℝ)^k*s) :
    ∃ j ≤ k, (2:ℝ)^j*s ≤ r ∧ r ≤ 2 * ((2:ℝ)^j*s) := by
  induction k with
  | zero =>
    exact ⟨0,le_rfl,by simpa using hl,
      hu.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
  | succ k ih =>
    rcases le_total r ((2:ℝ)^k*s) with h|h
    · obtain ⟨j,hj,x,y⟩ := ih h
      exact ⟨j,hj.trans k.le_succ,x,y⟩
    exact ⟨k,k.le_succ,h,by rwa [pow_succ',mul_assoc] at hu⟩

theorem envelope_real (hζ : 0 ≤ ζ) (hs : 0 < s)
    (hh : ∀ j ≤ k, ((2:ℝ)^j*s)^ζ * D ν X ((2:ℝ)^j*s) ≤ A)
    (hl : s ≤ r) (hu : r ≤ (2:ℝ)^k*s) : r^ζ * D ν X r ≤ (2:ℝ)^ζ * A := by
  obtain ⟨j,hj,hr,hr'⟩ := bracket hs hl hu
  have hpow := Real.rpow_le_rpow (hs.le.trans hl) hr' hζ
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
  refine (mul_le_mul hpow (D_anti ν X hr) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh j hj) (by positivity)

theorem envelope {s : ℕ} (hζ : 0 ≤ ζ) (hs : 0 < s)
    (hh : ∀ j ≤ k, ((2:ℝ)^j*s)^ζ * D ν X ((2:ℝ)^j*s) ≤ A)
    (hl : (s:ℝ) ≤ r) (hu : r ≤ (2:ℝ)^k*s) : r^ζ * D ν X r ≤ (2:ℝ)^ζ * A :=
  envelope_real hζ (Nat.cast_pos.mpr hs) hh hl hu

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
