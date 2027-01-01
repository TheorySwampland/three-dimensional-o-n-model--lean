module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Slice

/-! The two marginals in the ancestor estimate are the true fine subbox and the full coarse box. Both are on a single channel experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach attach_mean)
open Reference
open Meet.Taylor (table)

variable {X B : Type} [Fintype X] [Fintype B]
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {d : ℕ} {K : Channel d A} {S T U : Finset Site} {q z : Letters A}

theorem input_pull (p : Law X) (F : X → Law B) (g : X → ℝ) :
    (attach p F).mean (g ∘ Prod.fst) = p.mean g := by
  rw [attach_mean]
  simp only [Function.comp_apply,Law.mean_const]

theorem output_pull (p : Law X) (F : X → Law B) (g : B → ℝ) :
    (attach p F).mean (g ∘ Prod.snd) = (p.bind F).mean g := by
  rw [attach_mean,Law.bind_mean]
  rfl

theorem input_box (hq : ∀ S x, 0 < entries q S x) (h : K.support T ⊆ U)
    (hs : S ⊆ U) (g : (↥S → A) → ℝ) :
    (attach (table q hq U) (Meet.Taylor.kernel h)).mean
        (g ∘ (Meet.Reading.project hs ∘ Prod.fst)) = (table q hq S).mean g :=
  (input_pull (table q hq U) (Meet.Taylor.kernel h) (g ∘ Meet.Reading.project hs)).trans
    (Word.Survey.push_project q hs g)

theorem output_box (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
    (h : K.support T ⊆ U) (he : K.push q = z) (g : (↥T → A) → ℝ) :
    (attach (table q hq U) (Meet.Taylor.kernel h)).mean (g ∘ Prod.snd) =
      (table z hz T).mean g := by
  rw [output_pull,Meet.Taylor.push_mean,he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
