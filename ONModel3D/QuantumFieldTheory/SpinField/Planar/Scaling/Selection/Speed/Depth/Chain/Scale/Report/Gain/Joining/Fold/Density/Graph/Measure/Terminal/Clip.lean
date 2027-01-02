module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Middle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reserve a high moment for the exterior before trading the terminal product against it. The moment order is independent of the number of original letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open Real (exp)
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype E] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {J : ι → Type} [∀ i, Fintype (J i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {V : ∀ i, Kernel (↥S → A) (J i)}
    {u : ∀ i, J i → Direction} {v : ∀ i, I i → Direction}
    {P : Kernel (↥S → A) E} {a : E → Direction}
    {W : Set Site} {Y : (↥S → A) → Direction}


open Reconcile.Bundle (Permits)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
variable {j n b : ℕ} {σ H G D F L : ℝ}
def High (k n : ℕ) (F H L : ℝ) : Prop :=
  ∀ j : ℕ, ∀ {Ω C : Type} [Fintype Ω] [Fintype C]
      (Q : Model Ω) (P : Kernel Ω C) (a : C → Direction) (Z : Ω → Direction),
    Q.price (Kernel.reveal id) k 4 ≤ exp (L*j)^4 →
    BoundedJet (baseline Q) k 4 (exp (H*j)) Z →
    (∑ o, Q.charge P o * testNorm k 1 (a o)^n) ≤ exp (F/2*j)^n →
    testNorm k 1 (Q.law (report P a * Z) -
      Q.law (report P (fun o => Crop.cut 1 F k j 1 (a o)) * Z)) ≤ exp (-2*j)

theorem high (k : ℕ) (hF : 0 < F) (H L : ℝ) : ∃ n ≥ 4, High k n F H L := by
  obtain ⟨n,hn,h⟩ := Replacement.middle k hF L H 2
  refine ⟨n,hn,?_⟩
  intro j Ω C _ _ Q P a Z hq hz ha
  exact h j 1 le_rfl (Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)) Q P a Z hq hz
    (by rwa [one_mul])

omit [Fintype A] in
theorem ordinary (P : Kernel (↥S → A) E) : Located P Set.univ := by
  intro x y h
  exact congrArg P.prob (funext fun i => h i (Set.mem_univ _))

omit [Fintype A] [DecidableEq ι] in
theorem price (T : ∀ i, Kernel (↥S → A) (I i)) (hH : 0 ≤ H)
    (hn : Fintype.card ι ≤ n) (hv : ∀ i y, testNorm k 1 (v i y) ≤ exp (H*j))
    (x : ↥S → A) :
    testNorm k 1 ((∏ i, report (T i) (v i)) x) ≤ exp ((n*H)*j) := by
  rw [Finset.prod_apply]
  have h₁ (i) : testNorm k 1 (report (T i) (v i) x) ≤ exp (H*j) :=
    ((ordinary (T i)).guard _ (Real.exp_pos _).le (hv i)).bound x
  have h₂ := WordJet.prod_le (test_one k 1).le univ (fun i => report (T i) (v i) x)
    (B := fun _ => exp (H*j)) (fun i _ => h₁ i)
  rw [prod_const,card_univ] at h₂
  rw [mul_assoc,Real.exp_natCast_mul]
  exact h₂.trans (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr
    (mul_nonneg hH (Nat.cast_nonneg _))) hn)

theorem small (hj : 2 ≤ j) :
    exp (-2*(j:ℝ)) + (exp (-2*j) + exp (-2*j)) ≤ exp (-(j:ℝ)) := by
  have h : (3:ℝ) ≤ exp j := (show (3:ℝ) ≤ j+1 by
    linarith only [show (2:ℝ) ≤ j by exact_mod_cast hj]).trans (Real.add_one_le_exp _)
  refine le_trans (b := (3:ℝ)*exp (-2*j)) (by ring_nf; exact le_rfl) ?_
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal
end
