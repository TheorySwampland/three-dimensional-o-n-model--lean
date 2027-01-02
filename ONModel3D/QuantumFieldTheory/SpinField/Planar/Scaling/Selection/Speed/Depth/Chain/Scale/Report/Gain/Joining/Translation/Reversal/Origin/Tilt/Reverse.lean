module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pressed

/-! Transport a word on an arbitrary nonempty subdomain, leaving the physical chart, the source, and the real parameter fixed. The outside slots are vacuum at the original observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Shield.Frontier.Letter.Activation.Record
open Precision.Seed (Bare Rows augmented allowance)
open Support (Fiber Space)
open scoped Classical Topology

variable {κ A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame κ} {η θ a b : Wide} {u r B t : ℝ} {X V : Finset Site}
    (D : Bare F u r X η θ B) (S : Start.Source F u r θ E) (v : E)

variable (J : Site → A → E →L[ℝ] Space F (r/2) r {0}) (U W : Site → A → Space F (r/2) r {0})
    (hA : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    (ha : η.val < b.val) (hb : b.val < θ.val)

def inverseRead (t : ℝ) (c : ↥X → A) :=
  N.eval _ (pressed D S v J U W t c ha hb) (predicted D hA hu o y b t)

variable {K₁ K₂ L : ℝ} {f : Flow.Family → ℝ}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥V => Space F (r/2) r {0}) ℝ}

set_option maxHeartbeats 2000000 in
theorem inverse_read (hr : 0 < r) (hl : r/2 ≤ u) (hs : r/2 < 1/2)
    (hx : X ⊆ V) (hne : X.Nonempty) (hd : D.Natural)
    (h₀ : y 0 = F.slice o η.width) (hy : AnalyticAt ℝ y 0)
    (hf : Steady F.cost F.period_pos o f) (hi : Initial.Place.Invariant F f)
    (ho : Displays θ (onChart hA hu r V η θ o y 0) O) (ht : t ≠ 0)
    (hR : Rows S J U W K₁ K₂ t)
    (hK : allowance θ (K₁+K₂) ≤ B) (hv : ‖v‖ ≤ L * ‖t‖)
    (hsmall : wordRate b θ B L * |t| ≤ 1/2)
    (ha₀ : η.val < a.val) (ha₁ : a.val < b.val)
    (hc : Real.exp (2 * Shield.Frontier.Letter.Activation.Record.charge B 1 a b * |t|) ≤ 3/2) (c : ↥X → A) :
    inverseRead D S v J U W hA hu o y ha hb t c =
      O (fun i => pad θ X
        (fun j => W j.val (c j) + augmented J U W t j.val (c j) (t,v)) i.val) := by
  have hX := center_reading hA hu r X (ha.trans hb).le h₀ hy hf
  have hV := center_reading hA hu r V (ha.trans hb).le h₀ hy hf
  rw [← hf θ] at hi
  have hm := section_displays hr hl hA hs hi hX
  have hsum := pressed_summable D S v J U W t c ha hb hR hne hK hv hsmall ht
  have he := pressed_chart D S v J U W t c hA hu o y ha hb hd hm ht hsum ha₀ ha₁ hc
  exact he.symm.trans (padded hr hl hA hs hx hi hX hV ho _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
