module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Ascent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Residual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform one-step bound on a block cylinder of sup norm at most one. -/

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

variable {U : X → Direction} {T : Y → Direction} {D I : ℝ}

def forwardPrice (A B E H M N P D : ℝ) :=
  E + (A + H*(payment D M N P 1 + payment D M N P 1) + B)

theorem block_estimate (hd : d ≤ k) (h : Independent K c f) (hu : ∀ y, |f y| ≤ 1)
    (hq : ∀ g, (attach p K).mean (g ∘ Prod.snd) = q.mean g)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V y) = 1)
    (hl : ∀ z w : X × Y, c z.2 = c w.2 → L z = L w)
    (hD : Residual (attach p K) Prod.snd (c ∘ Prod.snd) (W ∘ Prod.fst)
      (V ∘ Prod.snd) L k 2 D M N P)
    (ht : BoundedJet q k 2 H T)
    (hf : |coeff d (reading q T (centeredTest q c V (fun t => C (f t))))| ≤ A)
    (hg : |coeff d (reading q T (centeredTest q c V (reverseStep p K W (blockMean K f))))| ≤ B)
    (hr : |coeff d (reading p U (blockMean K f)) -
      coeff d (reading q T (reverseStep p K W (blockMean K f)))| ≤ E) :
    |coeff d (reading p U (blockMean K f)) - coeff d (reading q T (fun t => C (f t)))| ≤
      forwardPrice A B E H M N P D := by
  exact reduce_forward p K hd h hq hw hv hl
    (hD.test (by decide) (u := fun z => f z.2) (fun z => hu z.2))
    (hD.test (by decide) (u := fun z => (K z.1).mean f)
      (fun z => (K z.1).abs_mean_bound hu)) ht hf hg hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
