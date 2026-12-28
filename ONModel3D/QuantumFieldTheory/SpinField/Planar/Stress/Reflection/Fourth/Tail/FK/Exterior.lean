module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Split

/-!
# The outside factor after previously revealed clusters

Every exterior bond that still touches a free site is closed. The
exterior weight at the varying amplitudes is thus a constant times
a positive decreasing factor, even when the constant vanishes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK

open Critical.AxialComparison Uncolored.Tail
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval
open Classical

open Real

variable {V E : Type} [Fintype E] [DecidableEq V] {x y : E → V} {J : E → ℝ}
    {M : Finset V} {b : E → Bool}

def Sealed (x y : E → V) (J : E → ℝ) (M : Finset V) (b : E → Bool) : Prop :=
  ∀ e, J e ≠ 0 → b e = true → x e ∉ M ∧ y e ∉ M

def damping (x y : E → V) (J : E → ℝ) (M : Finset V) (b : E → Bool) (a u : V → I) :=
  ∏ e, if b e then 1 else exp (-bondStrength x y J (put M a u) e)

def fixed (x y : E → V) (J : E → ℝ) (b : E → Bool) (a : V → I) (τ : V → Bool) :=
  ∏ e, if b e then edge (J e) (signedCoordinate a τ (x e))
    (signedCoordinate a τ (y e)) true else 1

omit [DecidableEq V] in
theorem fixed_nonneg (hJ : 0 ≤ J) (b : E → Bool) (a : V → I) (τ : V → Bool) :
    0 ≤ fixed x y J b a τ :=
  Finset.prod_nonneg fun e _ => ite_nonneg (edge_nonneg (hJ e) _ _ _) zero_le_one

theorem put_continuous (M : Finset V) (a : V → I) : Continuous (put M a) := by
  refine continuous_pi fun x => ?_
  by_cases h : x ∈ M
  · simp only [put, ite_eq_left h]
    exact continuous_apply x
  · simp only [put, ite_eq_right h]
    exact continuous_const

theorem damping_pos (x y : E → V) (J : E → ℝ) (M : Finset V) (b : E → Bool)
    (a u : V → I) : 0 < damping x y J M b a u :=
  Finset.prod_pos fun _ _ => by split <;> positivity

theorem damping_continuous (x y : E → V) (J : E → ℝ) (M : Finset V) (b : E → Bool)
    (a : V → I) : Continuous (damping x y J M b a) := by
  refine continuous_finsetProd _ fun e _ => ?_
  by_cases h : b e = true
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact ((continuous_apply e).comp ((continuous_bondStrength _ _ _).comp
      (put_continuous M a))).neg.rexp

theorem damping_anti (hJ : 0 ≤ J) (M : Finset V) (b : E → Bool) (a : V → I) :
    Antitone (damping x y J M b a) := by
  intro u v h
  have hh : put M a u ≤ put M a v := by
    intro i
    by_cases hi : i ∈ M <;> simp [put, hi, h i]
  refine Finset.prod_le_prod₀ (fun _ _ => by split <;> positivity) fun e _ => ?_
  split
  · exact le_rfl
  · exact exp_le_exp.mpr (neg_le_neg (monotone_bondStrength x y hJ hh e))

theorem Sealed.weight_eq (h : Sealed x y J M b) (a u : V → I) (τ c : V → Bool) :
    weight x y J (put M a u) (signPut M τ c) b =
      fixed x y J b a τ * damping x y J M b a u := by
  rw [weight, fixed, damping, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : b e = true
  · simp only [he, ↓reduceIte, mul_one]
    by_cases hj : J e = 0
    · simp only [hj, edge_zero]
    obtain ⟨hx, hy⟩ := h _ hj he
    simp only [signedCoordinate, radius, put, signPut, ite_eq_right hx, ite_eq_right hy]
  · have h' := Bool.eq_false_iff.mpr he
    simp only [h', Bool.false_eq_true, ↓reduceIte, one_mul, edge_signed, false_implies,
      coefficient, bondStrength]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK
end
