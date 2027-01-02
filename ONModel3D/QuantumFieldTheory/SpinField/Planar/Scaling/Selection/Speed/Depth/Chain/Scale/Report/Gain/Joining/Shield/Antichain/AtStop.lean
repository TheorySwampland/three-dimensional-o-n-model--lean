module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.AtLevel

/-! Charge the finite corrected cylinder starting at its own tested generation. The same underlying physical valuation and normalization apply to the whole trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset Filter
open scoped Classical Topology
open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open Precision.Chart (valuation represents exposed pull)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B : Type} {m i j n N R : ℕ} {S : Finset Site}

variable [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {T : Tilt (Word B m)} {s : ℝ}
    {D : ↥(box R) → Type} [∀ y, NormedAddCommGroup (D y)] [∀ y, NormedSpace ℝ (D y)]
    (O : ContinuousMultilinearMap ℝ D ℝ)
    (J : Word B m → Law B) (U : ∀ y, Word B m → D y) (G : ∀ y, B → D y)
open Precision (Layer schedule)
open Precision.Partition (Objects)
open Translation.Packet (capacity)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log exp)
open Stop (Carried primary envelope primary_count)

variable {q K₀ C H F z : ℝ} {w M d : ℕ}
    {E : ℕ → Objects} {G₀ : ℕ → Finset Site → ℝ → ℝ → Prop}

set_option maxHeartbeats 1100000 in
theorem at_stop (p : Law B) (h : ∀ z ∈ S, (i,z) ∈ (charts T R n).nodes)
    (hs : S ⊆ box N) (hz : T.zone ⊆ box R) (hv : box (Precision.window m N i) ⊆ box R)
    (hp : Positive T s)
    (hr : represents O J U (fun y => Precision.Chart.price T s y.val) G)
    (hu : ∀ x : ↥(box R) → Word B m, O (fun y => U y (x y)) = exposed T s (box R) x)
    (K : Rules B m) (g : (↥S → B) → ℝ)
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hF : 0 ≤ F)
    (he : ∀ j < d, ∀ X ∈ E j, Precision.Count.Connected H X)
    (hq : 0 < q) (ha : Precision.Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hK : 0 ≤ K₀) (hb : 2 ≤ (width m:ℝ)) (hM : 0 < M)
    (hc : Translation.Packet.allowance m H*K₀ ≤ C) (hi : i ≤ d)
    (h₀ : Carried (single h) H E (envelope m M q K₀) d F G₀)
    (h₁ : G₀ i ∅ (valuation O G (central K (single_node h) (testAt h g)) /
      valuation O G (fun _ => 1)) z) :
    ∃ R₀ : Register Site, (∑ j ∈ range (d-i), (R₀.stops j).card) ≤ S.card ∧
      Layer F w (d-i) (schedule C ((((width m:ℝ)^M)⁻¹)^i)) 0 R₀
        (Precision.Circuit.Cylinder.mean T s J (Precision.Circuit.Cylinder.read K (Precision.inside hs g) i)) z := by
  refine ⟨primary (single h) i,(primary_count ..).trans (single_card h),?_⟩
  rw [observe O J U G p h hs hz hv hp hr hu K g]
  exact h₀.from_level hH hw hF he hq ha hK hb hM hc hi (fun _ hj => single_other h hj) h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
