module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Passive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Initial
import Mathlib.Tactic.Ring

/-! The normalized initial measure extends on the same disk as the active inversion and the remaining letters. Its prefactor depends on the number of prescribed sites, not the size of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk

open Filter Finset Metric Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Scalar (Hull embed embed_norm)
open Acceleration.Support (Space Fiber)
open scoped Classical Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : ℝ → E} {s C K : ℝ}

set_option maxHeartbeats 1000000

open Translation (Tilt)
open Translation.Interior.Leading (peel)
open Activation.Record (row unmarkedGraph wordSlope wordCharge wordCost singleRow)
open Shield.Zoom (Columns)
open Real (exp)
open Acceleration.Support (unit)

variable {A I Z κ : Type} [Fintype A] [MeasurableSpace A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {η θ a : Wide} {u r B C₁ K₁ : ℝ}
    (T : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r T.zone η θ B C₁ K₁)
    (ha : η.val < a.val) (hb : a.val < θ.val)
    (d : Record.Crops (record P) tracked (Label.start z,∅,unit F u r T.zone))
    {Y W U : Finset Site} {D R t : ℝ}

local notation "D₀" => Record.tighten (record P) ha hb

open Band (Motion)
open Translation.Reversal.Monomial (frozen unfilled)

variable [Nonempty A] {V : Finset Site} {χ ξ : Wide} {L v : ℝ}
    (p₀ : ↥V → Z) (hχ : a.val ≤ χ.val) (hξ : ξ.val ≤ a.val)
    (Q : Kernels ↥V Z F u r T.zone η θ B C₁ K₁)
    (d₀ : Record.Crops (record Q) tracked (Label.start z,∅,unit F u r T.zone))
    (y₀ : ℝ → ∀ i : ↥V, Space F v r {i.val})
    (hy : ∀ i, Nonempty (Motion K L (fun t => y₀ t i)))

include d₀ hy in
theorem seed (hW : W ⊆ T.zone) (hT : T.Disk R D)
    (hs : 0 < s) (hs' : s ≤ R) (ht : s*growth T b₀ Q ha hb ≤ 1/2)
    (hK : 1 ≤ K) (hk : s*K ≤ 1/2) {p : ℕ} (hp : V.card ≤ p) (u₁ : ℝ) :
    Admits s (8*exp θ.val*(4*K)^p * (letterRate A D*growth T b₀ Q ha hb)^W.card)
      (fun t => Entry.seed p₀ hχ hξ T b₀ z Q ha hb y₀ u₁ t W) := by
  have hm := active T b₀ z Q ha hb d₀ (U := T.zone \ V) sdiff_subset hW hT hs hs' ht
  have hn := passive hy hK hk hp (Entry.names V W)
  have hh := (hm.product hn).linear (Entry.attach p₀ hξ (hξ.trans hχ) u₁ (V ∪ W))
    (N.norm_push_le _ _ _ _ _ _)
  refine (hh.mono le_rfl (le_of_eq (by ring))).congr (.of_forall ?_)
  intro t
  simp only [Entry.seed,Entry.rowAt,Entry.packed,map_smul,_root_.smul_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end
