module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Price
import Mathlib.Tactic.Linarith

/-! The native spherical endpoint observation of a narrowed graph equals its ordinary local top reading after unit conversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} [Fintype κ] {F F' : Frame κ} {b : Book κ}
    {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ u : ℝ}
    {U : Atlas.Space} {w y : Family} {M : Model F} {K : ℝ} {ρ t : Spacing}

open Mixed.Terminal (Same Smaller chart edit magnify law_changes)

open Registration.Patch.Cut (Packed Reaches OpenAt)
open Registration.Patch (image union Ready UnitAt)

theorem leg (p : Grade.Sample l b η C A Δ) (h : Ready M K t)
    (hk : K = 4*M.radius) (hs : ρ.val ≤ 1/4) (z : Anchor U)
    (hg : M.Valid (fun _ : _root_.Unit => U) (ρ.val/K) {()} (Footprint.realize z ρ y))
    (j : Fin F.ends.count) :
    let f := image z ρ t (F.ends.outer j)
    let g := Footprint.realize z ρ y
    (union g f).value z.pole b p.L p.D F =
      p.L (g.state z.pole b p.L p.D F * word ℝ (f.place z.pole)) := by
  have hh := room hk hg
  have h₁ : Packed M (Footprint.realize z ρ y) :=
    ⟨hg.2.1,hg.2.2.1,hh.small (by linarith only [hs])⟩
  have h₂ := packed h hs z j
  have h₃ := separated h hs z hh j
  have h₄ := own (w := z.pole) h₁.internal (fun _ => rfl)
  have h₅ := own (w := z.pole) h₂.internal (fun _ => rfl)
  dsimp only
  rw [Graph.value,Patch.Cut.factorize b p.L p.D h.fit h₁ h₂ h₃ z.norm h₄ h₅,
    Patch.Cut.ordinary b p.L p.D h.fit (Patch.Cut.legal h.fit h₂ z.norm h₅) (fun _ => rfl)]

omit [Fintype κ] in
theorem identity (z : Atlas.Space) (Y : Space ℝ) : Mixed.lift ℝ z z Y = Y := by
  change Mixed.lift ℝ z z Y = AlgHom.id ℝ (Space ℝ) Y
  apply token_ext
  intro a
  rw [Mixed.lift_token,show Mixed.leg z z a = a from Sum.inl.inj (Mixed.item_self z (.inl a))]
  rfl

set_option maxHeartbeats 600000 in
theorem read (p : Grade.Sample l b η C A Δ) (he : F.ends = b.ends) (_hF : Fit F')
    (hp : F.protect = F'.protect) (hr : F.ratio.val = F'.ratio.val)
    (hb : F.ends = F'.ends) (h : Ready M K t) (hk : K = 4*M.radius)
    (e : UnitAt F K (ρ.val/K) ρ) (z : Anchor U) {w : Slot.Local F' u} {y : Family}
    (hw : Bonds w.val y)
    (hg : M.Valid (fun _ : _root_.Unit => U) (ρ.val/K) {()} (Footprint.realize z ρ y))
    (k : κ) :
    factor p.δ w.val * (∑ j, (F.ends.left k j * Patch.correction F t p.δ j) *
      ((union (Footprint.realize z ρ y)
        (image z ρ t (F.ends.outer j))).value z.pole b p.L p.D F)) =
      factor p.δ y * Mark.top F' p.L (b.state p.L p.D F' w.val) k := by
  have ht := Unit.rear p he z ρ t z.pole ((Footprint.realize z ρ y).state z.pole b p.L p.D F) k
  rw [identity] at ht
  refine Eq.trans ?_ (transfer p h.fit (hb.symm.trans he) hp hr z ρ w.property.1 hw k)
  rw [ht]
  refine congrArg (factor p.δ w.val * ·) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [leg p h hk e.short z hg j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top
end
