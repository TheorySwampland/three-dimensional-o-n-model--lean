module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Match.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Grow

/-! Normalize using the original family alone. In this comparison
the joined diagram has the same spatial units as the original,
without a second normalization of its new arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow
open Flow.Mark (Book Space)
open Flow.Mark.Book (motion)
open Graph.Measure (scaled unit)
open WordJet (Direction)
open scoped Classical

variable {κ : Type} {F : Frame κ} {t : F.Tone} {g q : Sphere} {v : Flow.Family}
    {N : Tuning κ} (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)

include ht

theorem shrunk (hc : Room.ClearAt F v g) :
    ∃ q, Room.ClearAt F t.val.val q ∧ motion (unit F v) q = g := by
  let k := Flow.period F.ratio.val F.period v
  let c := Flow.step F.period F.period_pos (-k)
  refine ⟨motion c g,?_,?_⟩
  · rw [ht]
    exact clear (a := c) (p := -k) rfl hc
  have he : (unit F v).val * c.val = 1 := by
    change F.period^k * F.period^(-k) = 1
    rw [zpow_neg,mul_inv_cancel₀ (zpow_pos F.period_pos _).ne']
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change (unit F v).val • c.val • g.1 = _
    rw [smul_smul,he,one_smul]
  change (unit F v).val * (c.val * g.2.val) = _
  rw [← mul_assoc,he,one_mul]

variable [Fintype κ] [DecidableEq κ] (b : Book κ)
    (L : Space Direction →ₗ[Direction] Direction)

theorem across (hf : Fit F) (hc : Room.ClearAt F t.val.val q) (hq : motion (unit F v) q = g)
    (hp : Flow.Slot.Placement F (1/3)) (ha : Room.Ample F N F.bound)
    (l : ℕ) (w : Fin F.ends.count) :
    observation b F (scaled L (unit F v))
      (Flow.join t.val.val (Flow.arm F.ratio F.ends.unit (F.ends.inner w) q l)) =
    observation b F L (Flow.join v (Flow.arm F.ratio F.ends.unit (F.ends.inner w) g l)) := by
  have hj : Legal F.protect F.ratio.val
      (Flow.join t.val.val (Flow.arm F.ratio F.ends.unit (F.ends.inner w) q l)).2 :=
    ((ha.terminal hf hp hc).joined w l).legal
  rw [observation,observation,Measure.scaled_apply,Measure.transported b L _ hf hj,
    Flow.Mark.scale_join,arm,hq,ht,Measure.restore]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
