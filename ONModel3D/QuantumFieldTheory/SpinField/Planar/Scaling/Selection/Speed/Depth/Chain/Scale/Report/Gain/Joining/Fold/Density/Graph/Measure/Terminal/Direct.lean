module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Weak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb a single exterior bound and the whole terminal prediction error at the enlarged depth. -/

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

variable {j n : ℕ} {σ H G D F : ℝ}

theorem direct (hH : 0 ≤ H) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hn : Fintype.card ι ≤ n) (hp : Permits n j H (G+F) D)
    (ha : Q.Faithful (P.join (Kernel.independent T)) k (Arm.test σ k j) δ (exp (-D*j)))
    (hd : Pairwise fun i l => Disjoint (U i) (U l))
    (hw : ∀ i, Disjoint (U i) W)
    (hY : Guard k 1 W (report P a) (exp (F*j)))
    (hb : ∀ e, testNorm k 1 (a e) ≤ exp (F*j))
    (h : ∀ i, Relay.Positive.Leg Q (T i) (V i) (U i) k 1 (exp (H*j)) (exp (-D*j)) (u i) (v i)) :
    testNorm k 1 (Q.law (report P a * ∏ i, report (T i) (v i)) -
      Q.law (report P a * ∏ i, report (V i) (u i))) ≤ exp (-G*j) := by
  have h₁ := measured (Real.one_le_exp_iff.mpr (mul_nonneg hH (Nat.cast_nonneg _)))
    (Real.exp_pos _).le (TreeJet.test_le hσ k j) hδ ha hd hw hY hb h
  refine (Exchange.Assembly.expand _ hσ k j).trans
    ((mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans ?_)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hp _ hn σ δ hσ' hδ') (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal
end
