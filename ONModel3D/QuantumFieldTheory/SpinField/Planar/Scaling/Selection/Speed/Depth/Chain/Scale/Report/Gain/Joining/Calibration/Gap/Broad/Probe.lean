module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Pad

/-! Evaluate a translated probe in every exterior socket. The
identity uses exactly the original weights from the source signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset Function
open Slot (Room scale Mass)
open Letter.Period.Magnetic
open Report (tile zone center site site_mem Step Active Mode vacuum)
open Packing (Grid)
open Recovery.Letter (Word)
open Acceleration.Menu (Signal Fits wordGraph)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Physical (Block)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u t γ σ Δ : ℝ}
    {η : Wide} {m M N a q w n j : ℕ} {p : Flow.Pattern}
    (S : Step F u Δ σ m A Θ) (s : Active m S.r) (k : Fin s.val.card)
    (B : Bands F m M N u) (hu : 1/3 ≤ u) (he : S.r + (tile F m M).val*u ≤ u)
    (v : Fin s.val.card → Mode A)

local notation "Y" => fan S B hu he s v k
local notation "r" => Subtype.val (scale F w)
local notation "E" => Mass F u

open Column (probe inner word)

set_option maxHeartbeats 900000 in
theorem evaluate (b : Block F m u t) (h : Room F u η γ)
    (hr : 0 ≤ S.r) (ht : t < 1/2) (hq : (width q:ℝ)/width m ≤ t-S.r)
    (ha : a ≤ M) (hy : Local.Tile F.ratio.val q a w) (hn : n < a)
    (c : Fits F u r q j n p) (hc : ∀ i, Initial.Place.Open c.layout i)
    (d : Signal A F u Δ σ) (hop : S.op = d.R) (hm : S.mark = d.mark) (z : A)
    (hC : 1 < S.clearance) (hσ : B.fraction + u ≤ 1)
    (h₀ : S.r + (tile F m M).val < u)
    (U : A → E) (hU : ∑ x, U x = vacuum F u η)
    {o : F.Tables} {x : Table.Map F.Tone}
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hR : Release.Colors h o S x U) {O : Family} (hO : Symmetry.Cube.Cover F u O) :
    let L := Symmetry.Cube.probe h o O
    let D := Array.extend (zone m t) z (Array.row (b.test η h.fit.one L) (fun _ => U))
    let f := probe S s k B hu he v hr ht hq a
    ∑ y, f.marginal D y * d.weight r q j n 0 (a-n) p y =
      (fan S B hu he s v k).observe η h.fit.one L (Release.live S s v x U) a
        (wordGraph h p r q j n (Local.vector d j n (a-n) (x,U))) := by
  dsimp only
  rw [Probe.sum_marginal,Broad.step S B hu he s v k h o hO hi hC ha hR]
  refine (Column.sum S s k B hu he v b h hr ht hq ha hy hn.le c d z U hU _
    ⟨_,fun _ => rfl⟩ (Symmetry.Cube.permutes h o hO hi)).trans ?_
  symm
  refine socket h o hO hi Y ha (Nat.ne_zero_of_lt hn) hσ
    (lt_of_le_of_lt (add_le_add (inner S s k) le_rfl) h₀) _ _ _ ?_
  exact fun _ hO' => word h d S hop hm hR hi c hc (Nat.sub_pos_of_lt hn).ne' hO'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
