module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Ascent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate a forward conditional at the moment order needed to read the signed rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)

variable {X Y Z : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)
    {k r : ℕ} {q : Law Y} {c : Y → Z}
    {W : X → Direction} {V : Y → Direction} {L : X × Y → Direction}
    {f : Y → ℝ} {g : Y → Direction} {B E D : ℝ}

def fee (E B D : ℝ) := payment E B B B 1 + payment E B B B 1 + B*D*B

theorem gap (hr : 0 < r) (h : Independent K c f) (hu : ∀ y, |f y| ≤ 1)
    (hq : ∀ u, (attach p K).mean (u ∘ Prod.snd) = q.mean u)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V y) = 1)
    (hl : ∀ z w : X × Y, c z.2 = c w.2 → L z = L w)
    (hR : Residual (attach p K) Prod.snd (c ∘ Prod.snd) (W ∘ Prod.fst)
      (V ∘ Prod.snd) L k r E B B B)
    (hV : BoundedJet q k (2*(2*r)) B V)
    (hg : BoundedJet q k (2*(2*r)) D (reverseStep p K W (blockMean K f) - g)) :
    BoundedJet q k r (fee E B D) (fun y =>
      conditional q.mass c V (fun t => C (f t)) y - conditional q.mass c V g y) := by
  let u := reverseStep p K W (blockMean K f)
  have ha : BoundedJet q k r (payment E B B B 1 + payment E B B B 1) (fun y =>
      conditional q.mass c V (fun t => C (f t)) y - conditional q.mass c V u y) := by
    apply (bounded_pull hq hr _ _).mp
    unfold u
    rw [forward_gap p K h hq hw hv hl]
    exact (hR.test hr (u := fun z => f z.2) (fun z => hu z.2)).minus
      (hR.test hr (u := fun z => (K z.1).mean f) (fun z => (K z.1).abs_mean_bound hu)) hr
  have hi : BoundedJet q k (2*r) B (fun y => (project univ q.mass c V y)⁻¹) := by
    apply (bounded_pull hq (by positivity : 0 < 2*r) _ _).mp
    have he := hR.output
    simp only [project_pull hq] at he
    exact he
  have hb := conditional_gross c hV hi (f := fun y => u y - g y) hg
  simpa only [conditional_sub,sub_add_sub_cancel,fee] using ha.plus hb hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward
end
