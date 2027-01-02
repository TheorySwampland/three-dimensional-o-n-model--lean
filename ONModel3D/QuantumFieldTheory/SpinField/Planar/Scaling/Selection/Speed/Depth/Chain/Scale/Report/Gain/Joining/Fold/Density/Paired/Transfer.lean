module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Predicted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Reference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The measured exterior product and the original point can be replaced separately. Each replacement is tested against the actual prediction on the common interior ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Finset Real TreeJet WordJet PowerSeries
open Pairing (reading)
open scoped Classical

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {S : Finset Site} {D E : Set Site}
    {Q : Model (↥S → X)} {P : Kernel (↥S → X) I}
    {T : Kernel (↥S → X) J} {a : J → Direction}
    {k : ℕ} {r H A Y η : ℝ} {f : I → Direction}
    {O R F : (↥S → X) → Direction}

theorem clipped (hp : Prediction Q k r D P F f H η)
    (hl : Located T Dᶜ) (ha : 0 ≤ A) (hu : ∀ i, testNorm k r (a i) ≤ A)
    (hh : 1 ≤ H)
    (hs : testNorm k r (Q.law (O*F) - Q.law (report T a*F)) ≤ A*H*η) :
    testNorm k r (Q.law (O*F) - reading Q (report T a) P f) ≤ A*(2*H*η) := by
  have hv := Pairing.tested hp hl ha hu
  have hx := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha hh) hp.link.nonneg
  exact (WordJet.Refine.triangle ..).trans ((add_le_add hs (hv.trans hx)).trans_eq (by ring))

theorem point (hp : Prediction Q k r D P F f H η)
    (hr : Prediction Q k r E T R a H η)
    (hd : Disjoint E D) (hy : 1 ≤ Y) :
    testNorm k r (Q.law (R*F) - reading Q (report T a) P f) ≤ Y*(2*H*η) := by
  have h₁ := hp.link.test hd.symm hr.link.left
  rw [mul_comm F,mul_comm (report P f)] at h₁
  have h₂ := hr.link.test hd hp.link.right
  have h₀ := hp.link.left.nonneg
  have he := hp.link.nonneg
  exact (WordJet.Refine.triangle ..).trans ((add_le_add h₁ h₂).trans
    (le_trans (le_of_eq (by ring : η*H + η*H = 2*H*η))
      (le_mul_of_one_le_left (by positivity) hy)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
