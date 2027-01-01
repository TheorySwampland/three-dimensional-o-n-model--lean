module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Commutator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-step reverse reading and two centered tests suffice for the forward discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)

variable {X Y Z : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)
    {k d : ℕ} {q : Law Y} {c : Y → Z}
    {W : X → Direction} {V : Y → Direction} {L : X × Y → Direction}
    {f : Y → ℝ} {A B E H M N P : ℝ}

theorem inherit_error (h : Independent K c f)
    (hq : ∀ g, (attach p K).mean (g ∘ Prod.snd) = q.mean g)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V y) = 1)
    (hl : ∀ z w : X × Y, c z.2 = c w.2 → L z = L w)
    (h₁ : BoundedJet (attach p K) k 2 M (liftedCost p K c W V L (fun z => C (f z.2))))
    (h₂ : BoundedJet (attach p K) k 2 N
      (liftedCost p K c W V L (blockMean K f ∘ Prod.fst))) :
    BoundedJet q k 2 (M+N) (fun y => conditional q.mass c V (fun t => C (f t)) y -
      conditional q.mass c V (reverseStep p K W (blockMean K f)) y) := by
  apply (bounded_pull hq (by decide : 0 < 2) _ _).mp
  rw [forward_gap p K h hq hw hv hl]
  exact h₁.minus h₂ (by decide)

variable {U : X → Direction} {T : Y → Direction}

theorem reduce_forward (hd : d ≤ k) (h : Independent K c f)
    (hq : ∀ g, (attach p K).mean (g ∘ Prod.snd) = q.mean g)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V y) = 1)
    (hl : ∀ z w : X × Y, c z.2 = c w.2 → L z = L w)
    (h₁ : BoundedJet (attach p K) k 2 M (liftedCost p K c W V L (fun z => C (f z.2))))
    (h₂ : BoundedJet (attach p K) k 2 N
      (liftedCost p K c W V L (blockMean K f ∘ Prod.fst)))
    (ht : BoundedJet q k 2 P T)
    (hf : |coeff d (reading q T (centeredTest q c V (fun t => C (f t))))| ≤ A)
    (hg : |coeff d (reading q T (centeredTest q c V (reverseStep p K W (blockMean K f))))| ≤ B)
    (hr : |coeff d (reading p U (blockMean K f)) -
      coeff d (reading q T (reverseStep p K W (blockMean K f)))| ≤ E) :
    |coeff d (reading p U (blockMean K f)) - coeff d (reading q T (fun t => C (f t)))| ≤
      E + (A + P*(M+N) + B) := by
  have he := inherit_error p K h hq hw hv hl h₁ h₂
  have ho := via_exterior hd ht hf hg he
  rw [abs_sub_comm] at ho
  exact (abs_sub_le _ _ _).trans (add_le_add hr ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
