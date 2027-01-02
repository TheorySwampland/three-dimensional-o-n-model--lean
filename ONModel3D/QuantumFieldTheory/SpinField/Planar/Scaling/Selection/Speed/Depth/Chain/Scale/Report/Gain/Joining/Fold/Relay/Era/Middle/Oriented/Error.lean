module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the error for the signed test and the error for its transferred arms on the same two-point measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

open Real (exp log)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {k : ℕ} {σ H E K : ℝ}

variable {O₀ : (↥V → A) → Direction} {U : Set Site} {B : ℝ} {J M M₀ C l : ℕ}


variable {Q : Model (↥V → A)} {Y : Direction} {H₁ : ℝ}
local notation "e₀" => exp (-(M₀:ℝ)*j)

theorem reverse (h : Agrees Q k U H e₀ O O₀) (h₁ : H₁ ≤ H) :
    Agrees Q k U H₁ (e₀ + e₀) O₀ O := by
  intro Z hZ
  rw [← neg_sub,map_neg_eq_map]
  exact (h Z (hZ.mono (Set.Subset.refl _) h₁)).trans
    (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem tested (hh : 1 ≤ j)
    (h : Agrees Q k U H (exp (-((M₀:ℝ)+1)*j)) O O₀)
    (ht : Guard k 1 U X H)
    (he : testNorm k 1 (Y-Q.law (O*X)) ≤ exp (-((M₀:ℝ)+1)*j)) :
    testNorm k 1 (Y-Q.law (O₀*X)) ≤ e₀ := by
  have hj : (1:ℝ) ≤ j := Nat.one_le_cast.mpr hh
  have ha : 2 ≤ exp j := by linarith only [hj,Real.add_one_le_exp j]
  rw [← sub_add_sub_cancel Y (Q.law (O*X))]
  refine (map_add_le_add ..).trans ((add_le_add he (h X ht)).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem relax (h : Agrees Q k U H (exp (-((M₀:ℝ)+1)*j)) O O₀) :
    Agrees Q k U H e₀ O O₀ := by
  intro Z hZ
  refine (h Z hZ).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right
    (neg_le_neg (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
