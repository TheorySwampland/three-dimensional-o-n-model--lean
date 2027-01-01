module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Carry the estimate on the joint record to the next marginal. Only the old and new exterior projections enter the recurrence. -/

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

variable [Fintype T] {q : Law T} {d : T → Z} {U G : T → Direction}

theorem transfer_sheet (hr : 0 < r)
    (hq : ∀ g, p.mean (g ∘ e) = q.mean g)
    (hb : ∀ x y, a x = a y → b x = b y)
    (ht : Avoids p.mass a b (d ∘ e))
    (hw : ∀ x y, a x = a y → W x = W y)
    (hf : ∀ x y, a x = a y → f x = f y)
    (hW : ∀ x, constantCoeff (W x) = 1) (hU : ∀ x, constantCoeff (U x) = 1)
    (hl : ∀ x y, d (e x) = d (e y) → L x = L y)
    (h : Residual p e (d ∘ e) W (U ∘ e) L k r E M N P)
    (htest : BoundedJet p k (2*(2*(2*(2*r)))) D f)
    (hz : BoundedJet q k (2*(2*r)) H U)
    (hy : BoundedJet p k (2*(2*r)) I W)
    (hi : BoundedJet p k (2*r) J (fun z => (project univ p.mass (d ∘ e) W z)⁻¹))
    (hn : BoundedJet p k (2*(2*r)) B (fun y => G (e y) - conditional p.mass e W f y))
    (ho : BoundedJet p k (2*(2*r)) B (fun y => conditional p.mass b W f y - A y)) :
    BoundedJet p k r (H*B*P + payment E M N P D + I*B*J)
      (fun y => conditional q.mass d U G (e y) - conditional p.mass (d ∘ e) W A y) := by
  have he := boundary_transfer (V := U ∘ e) (R := G ∘ e) (c := d ∘ e) hr hb
    (fun _ _ h' => congrArg d h') ht hw hf hW (fun x => hU (e x)) hl h htest
    ((bounded_pull hq (by omega : 0 < 2*(2*r)) k U).mpr hz) hy hi hn ho
  rw [conditional_pull hq d U G] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
