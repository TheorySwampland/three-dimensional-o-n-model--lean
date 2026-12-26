module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Expand

/-! Moving linear fields between the spin law and the marked-path test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

variable {f g : (V → SpinSpace N) → ℝ} {w : V → ℝ} {b : Fin N}


def Admissible (g : (V → SpinSpace N) → ℝ) : Prop :=
  ∃ C : ℝ, ∃ B : V → Matrix (Fin N) (Fin N) ℝ, ∃ u : V → SpinSpace N,
    (∀ i, (B i).PosSemidef) ∧ ∀ y,
      g y = C * weight B y * Real.exp (∑ i, ⟪u i, y i⟫_ℝ)

omit [DecidableEq V] in
theorem mass_shift {C : ℝ} {u : V → SpinSpace N}
    (hg : ∀ y, g y = C * weight B y * Real.exp (∑ i, ⟪u i, y i⟫_ℝ))
    (f : (V → SpinSpace N) → ℝ) (r : V → ℝ) :
    mass J h (fun y => g y * f y) r = C * weighted J (h + u) (weight B) f r := by
  have he (y : V → SpinSpace N) : action J (h + u) y =
      action J h y + ∑ i, ⟪u i,y i⟫_ℝ := by
    simp only [action,Pi.add_apply,inner_add_left,Finset.sum_add_distrib,add_assoc]
  simp only [mass,weighted,shell,total,he,Real.exp_add,hg]
  rw [mul_left_comm C]
  refine congrArg (radius N r * ·) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae <| Eventually.of_forall fun _ => ?_
  dsimp only
  ring

theorem through_shift {C : ℝ} {u : V → SpinSpace N}
    (hg : ∀ y, g y = C * weight B y * Real.exp (∑ i, ⟪u i, y i⟫_ℝ))
    (i j : V) (r : V → ℝ) :
    through J h g i j r = C * through J (h + u) (weight B) i j r := by
  have he (a : V → ℝ) : mass J h g a = C * mass J (h + u) (weight B) a := by
    simpa only [mul_one,weighted_one] using
      mass_shift (J := J) (h := h) hg (fun _ => 1) a
  unfold through
  rw [← Mark.path_const_mul C (continuous_source (continuous_weight B) j)]
  congr 2
  ext x a
  simp [Mark.pin,he,mul_ite]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
