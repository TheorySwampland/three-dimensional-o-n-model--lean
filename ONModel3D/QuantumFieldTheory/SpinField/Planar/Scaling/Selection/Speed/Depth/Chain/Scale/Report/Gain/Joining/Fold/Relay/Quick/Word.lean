module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Quick.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the one-leg difference on each genuine marginal of the
independent kernel, then join the product to one common test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Quick

open Finset Real PowerSeries WordJet TreeJet
open scoped Classical

variable {A ι J : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype J]
    {S : Finset Site} {I : ι → Type} [∀ i, Fintype (I i)]
    {l k j : ℕ} {χ η D M σ E : ℝ}
    {Q : Model (↥S → A)} {P : Kernel (↥S → A) J}
    {T : ∀ i, Kernel (↥S → A) (I i)} {X : J → Direction}

local notation "a" => Arm.test σ k j

theorem word (f g : ∀ i, I i → Direction) (hn : Fintype.card ι ≤ l)
    (hD : 1 ≤ D) (hσ : 0 < σ) (hc : 0 ≤ χ) (hh : χ ≤ 1) (he : 0 ≤ E) (hη : 0 ≤ η)
    (hf : ∀ i y, testNorm k a (f i y) ≤ 6*D)
    (hg : ∀ i y, testNorm k a (g i y) ≤ 6*D)
    (h : ∀ i, (∑ o, Q.charge (T i) o * testNorm k 1 (f i o - g i o)^(0+1)) ≤ E)
    (hs : Q.Faithful ((Kernel.independent T).join P) k a χ η)
    (hM : 0 ≤ M) (hX : ∀ i, testNorm k a (X i) ≤ M) :
    testNorm k a (Q.law (report (Kernel.independent T) (fun y => ∏ i, f i (y i))*report P X) -
      Q.law (report (Kernel.independent T) (fun y => ∏ i, g i (y i))*report P X)) ≤
        rate l D*(E+η)*M := by
  have h₁ : 1 ≤ 6*D := by linarith only [hD]
  have h₂ : 0 ≤ 6*D := zero_le_one.trans h₁
  have hu := changed_fare Q T g f h₁ hg hf
    (fun i => reverse_fare (j := j) Q (T i) hσ (f i) (g i) (h i))
  exact (Compare.correction (M := (6*D)^(Fintype.card ι)) hs hc (by positivity) hM
    (product_bound h₂ hf) (product_bound h₂ hg) hX hu).trans
      (priced hn hD hh he hη hM)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Quick
end
