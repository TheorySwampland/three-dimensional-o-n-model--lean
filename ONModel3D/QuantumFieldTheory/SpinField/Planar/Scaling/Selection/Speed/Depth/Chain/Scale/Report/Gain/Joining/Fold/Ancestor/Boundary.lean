module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Residual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Truncation may change both the backward prediction and the fine exterior. Keep their errors separate from the change of weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {Ω X Y Z T : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ}
    {a : Ω → X} {b : Ω → Y} {e : Ω → T} {c : Ω → Z}
    {W V L f R A : Ω → Direction} {E M N P H I J B D : ℝ}

theorem two_boundaries (hb : ∀ x y, a x = a y → b x = b y)
    (hc : ∀ x y, e x = e y → c x = c y) (ht : Avoids p.mass a b c)
    (hw : ∀ x y, a x = a y → W x = W y)
    (hf : ∀ x y, a x = a y → f x = f y)
    (hW : ∀ x, constantCoeff (W x) = 1) (hV : ∀ x, constantCoeff (V x) = 1)
    (hl : ∀ x y, c x = c y → L x = L y)
    (R A : Ω → Direction) (z : Ω) :
    conditional p.mass c V R z - conditional p.mass c W A z =
      conditional p.mass c V (fun y => R y - conditional p.mass e W f y) z +
      error p.mass e c W V L f z +
      conditional p.mass c W (fun y => conditional p.mass b W f y - A y) z := by
  rw [conditional_sub p c V R,conditional_sub p c W _ A,
    retain p.positive hb hc ht hw hf hW hV hl]
  ring

theorem boundary_transfer (hr : 0 < r)
    (hb : ∀ x y, a x = a y → b x = b y)
    (hc : ∀ x y, e x = e y → c x = c y) (ht : Avoids p.mass a b c)
    (hw : ∀ x y, a x = a y → W x = W y)
    (hf : ∀ x y, a x = a y → f x = f y)
    (hW : ∀ x, constantCoeff (W x) = 1) (hV : ∀ x, constantCoeff (V x) = 1)
    (hl : ∀ x y, c x = c y → L x = L y)
    (h : Residual p e c W V L k r E M N P)
    (htest : BoundedJet p k (2*(2*(2*(2*r)))) D f)
    (hz : BoundedJet p k (2*(2*r)) H V)
    (hy : BoundedJet p k (2*(2*r)) I W)
    (hi : BoundedJet p k (2*r) J (fun z => (project univ p.mass c W z)⁻¹))
    (hn : BoundedJet p k (2*(2*r)) B (fun y => R y - conditional p.mass e W f y))
    (ho : BoundedJet p k (2*(2*r)) B (fun y => conditional p.mass b W f y - A y)) :
    BoundedJet p k r (H*B*P + payment E M N P D + I*B*J)
      (fun y => conditional p.mass c V R y - conditional p.mass c W A y) := by
  rw [funext (two_boundaries hb hc ht hw hf hW hV hl R A)]
  exact ((conditional_gross c hz h.output hn).plus (h.charge hr htest) hr).plus
    (conditional_gross c hy hi ho) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
