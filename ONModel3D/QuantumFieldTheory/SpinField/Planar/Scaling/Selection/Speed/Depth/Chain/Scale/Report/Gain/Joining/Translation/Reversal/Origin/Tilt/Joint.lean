module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Partial

/-! Keep the unactivated part of the missing set out of the local prediction while retaining its denominator cost. This is the first factor in the product rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Translation (Tilt)
open Joining.Precision.Chart (represents exposed)
open Joining.Precision.Seed (Bare Rows augmented allowance)
open Shield.Frontier.Letter.Activation.Record (wordRate)
open Support (Space Fiber)
open scoped Classical Topology

variable {κ A E : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame κ} {η θ a b : Wide} {u r B t : ℝ} {X V : Finset Site}
    {m : ℕ} (D : ∀ X, Bare F u r X η θ B) (S : Start.Source F u r θ E) (v : E)
    (J : Site → A → E →L[ℝ] Space F (r/2) r {0}) (U W : Site → A → Space F (r/2) r {0})
    (hA : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    (ha : η.val < b.val) (hb : b.val < θ.val)
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => Space F (r/2) r {0}) ℝ)
    (q : ↥V → Word A m → Space F (r/2) r {0}) (L : Word A m → Law A)
    {K₁ K₂ H : ℝ} {f : Flow.Family → ℝ} {T : Tilt (Word A m)}

set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

local notation "G₀" => fun (i : Site) (w : A) =>
  W i w + augmented J U W t i w (t,v)
local notation "P₀" => fun Z => inverseRead (D Z) S v J U W hA hu o y ha hb t

theorem joint {δ K : ℝ} {Y : Finset Site}
    (hr₀ : 0 < r) (hl : r/2 ≤ u) (hs : r/2 < 1/2) (hd : ∀ Z, (D Z).Natural)
    (h₀ : y 0 = F.slice o η.width) (hy : AnalyticAt ℝ y 0)
    (hf : Steady F.cost F.period_pos o f) (hi : Initial.Place.Invariant F f)
    (ho : Displays θ (onChart hA hu r V η θ o y 0) O) (ht : t ≠ 0)
    (hR : Rows S J U W K₁ K₂ t)
    (hK : allowance θ (K₁+K₂) ≤ B) (hv : ‖v‖ ≤ H * ‖t‖)
    (hsmall : wordRate b θ B H * |t| ≤ 1/2)
    (ha₀ : η.val < a.val) (ha₁ : a.val < b.val)
    (hc : Real.exp (2 * Shield.Frontier.Letter.Activation.Record.charge B 1 a b * |t|) ≤ 3/2)
    (hrep : represents O L q (fun i => Precision.Chart.price T t i.val)
      (fun i => G₀ i.val))
    (hq : ∀ x : ↥V → Word A m, O (fun i => q i (x i)) = exposed T t V x)
    (he : ∀ i : ↥V, ∑ w, q i w = blank F θ r)
    (h : T.Disk δ K) (ht' : |t| < δ) (hx : X ⊆ V) (hne : (V \ X).Nonempty)
    (g : Site → A → ℝ) (hg : ∀ z ∉ V \ X, ∀ a, g z a = 1)
    (hg' : ∀ z a, |g z a| ≤ 1) (hy' : Y ⊆ X) :
    |Switch.difference (fun Z => sumRead (P₀ Z) g) (V \ X) Y /
      (T.partition t).re| ≤ 2^X.card * (K*|t|)^Y.card := by
  refine partial_bound (g := privateMean L g) h ht' hx hy' ?_ (private_bound L hg')
  intro W₁ hW
  refine domain D S v J U W hA hu o y ha hb O q L hr₀ hl hs hd h₀ hy hf hi ho ht hR
    hK hv hsmall ha₀ ha₁ hc hrep hq he (union_subset sdiff_subset (hW.trans (hy'.trans hx)))
    (hne.mono subset_union_left) g ?_
  exact fun z hz => hg z fun hw => hz (mem_union_left _ hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
