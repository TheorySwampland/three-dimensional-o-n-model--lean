module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Crop.Error
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cut the full exterior report in one operation. Its geometric allowance is fixed independently of the small exponential loss and the requested precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement

open Finset PowerSeries WordJet TreeJet
open Actual.Ancestor (BoundedJet)
open Relay (center)
open Relay.Truncate (baseline)
open WordJet.Shield (average)
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I] {Q : Model Ω} {T : Kernel Ω I}
    {k : ℕ} {A B D H : ℝ} {F G O Z : Ω → Direction}


open Real (exp exp_pos)

theorem middle (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (A H M : ℝ) :
    ∃ n ≥ 4, ∀ j : ℕ, ∀ B : ℝ, 1 ≤ B → B ≤ exp j →
    ∀ {Ω I : Type} [Fintype Ω] [Fintype I]
      (Q : Model Ω) (T : Kernel Ω I) (f : I → Direction) (Z : Ω → Direction),
      Q.price (Kernel.reveal id) k 4 ≤ exp (A*j)^4 →
      BoundedJet (baseline Q) k 4 (exp (H*j)) Z →
      (∑ o, Q.charge T o * testNorm k 1 (f o)^n) ≤ (B*exp (δ/2*j))^n →
      testNorm k 1 (Q.law (report T f * Z) -
        Q.law (report T (fun o => Crop.cut B δ k j 1 (f o)) * Z)) ≤ exp (-M*j) := by
  let D := A+H+M+1
  refine ⟨4+Crop.extra D δ 4,Nat.le_add_right ..,?_⟩
  intro j B hB hB' Ω I _ _ Q T f Z hq hz hf
  have hf' := Crop.error (n := 1) (j := j) (q := Q.charge T) (T := univ) (f := f) (k := k)
    hB hδ (by decide : 0 < 4) (fun _ _ => Q.charge_nonneg ..) D
    (by rw [pow_one,mul_comm (exp _)]; exact hf)
  let g := fun o => Crop.cut B δ k j 1 (f o)
  have he : report T f - report T g = report T (fun o => f o - g o) := by
    funext x
    simp only [report,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hu : BoundedJet (baseline Q) k 4 (exp (-D*j)*B) (report T f - report T g) := by
    rw [he]
    refine Lag.Puncture.Condition.reported _ _ (by positivity) ?_
    simpa only [pow_one,Lag.Puncture.Condition.moment,g] using hf'
  have hv : BoundedJet (baseline Q) k 2 (exp (H*j)) Z := by
    have h₁ := uniform (O := (1 : Ω → Direction)) (k := k) Q zero_le_one
      (fun _ => (test_one ..).le)
    simpa only [Pi.one_apply,mul_one] using hz.product (r := 2) h₁
  rw [← Relay.Truncate.subtract,← sub_mul]
  refine (weighted (exp_pos _).le hq hu hv).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hB' (exp_pos _).le) (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  unfold D
  ring

theorem middle_bound {δ C W : ℝ} (h : 0 ≤ C*W) (k j : ℕ) (u : Direction) :
    testNorm k 1 (Crop.cut (exp (C*W)) δ k j 1 u) ≤ exp (C*W+δ*j) := by
  refine (Crop.cut_bound (Real.one_le_exp_iff.mpr h) δ k j 1 u).trans_eq ?_
  rw [pow_one,Real.exp_add,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
