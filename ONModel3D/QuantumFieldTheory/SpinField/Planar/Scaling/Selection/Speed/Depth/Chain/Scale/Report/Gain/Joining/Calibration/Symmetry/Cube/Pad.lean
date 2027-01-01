module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Padded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Remote

/-! Vacant places in the full array contribute the vacuum. Removing
them before testing is valid for all mixed exteriors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset Function
open Slot (Local Mass Room point)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Full.Pad (pad_nodes)
open Initial.Place (Invariant blank)
open Placement (Layout)
open Mark.Tree (nodes nodes_join)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {t k : ℕ}
    (h : Room F u η γ) (o : F.Tables)
    {O : Family} (hO : Cover F u O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

include hO hi

theorem permutes : Gap.Fan.Permutes η (probe h o O) := by
  intro x y he
  rw [probe,Slot.pairing_point,Slot.pairing_point,F.put_slice]
  apply hi (0,⟨1,one_pos⟩) _ _ (hO.join h.fit.one x) (hO.join h.fit.one y)
  rw [show Initial.Place.act (0,⟨1,one_pos⟩) = id from funext Gap.Fan.trivial_act,
    image_id,nodes_join,nodes_join,he]

theorem padded {p : Fin t → Fin k} (hp : Injective p)
    (L : Layout F u u k) (T : Layout F u u t)
    (hc : ∀ i, L.center (p i) = T.center i)
    (hs : ∀ i, L.scale (p i) = T.scale i)
    (Y : Fin k → Mass F u) (hy : ∀ i, i ∉ Set.range p → Y i = Report.vacuum F u η) :
    read h o L O Y = read h o T O (Y ∘ p) := by
  have hid : Gap.Array.Identifies (Initial.Tested (Ω := Local F u)) (point η) :=
    fun _ _ ha hb => ha.ext_point η hb
  let P := (probe h o O).compContinuousMultilinearMap (L.product η h.fit.one h.upper)
  have hP : Gap.Array.Tested Initial.Tested P := separate h o L O
  have ht : Gap.Array.Tested Initial.Tested (read h o T O) := separate h o T O
  refine Gap.Array.verify hid hP ht hp ?_ Y hy
  intro X hx hx'
  choose x he using hx'
  have hv : X = fun i => point η (extend p x (fun _ => blank F u) i) := by
    funext i
    by_cases hi : i ∈ Set.range p
    · obtain ⟨j,rfl⟩ := hi
      rw [hp.extend_apply,he]
    rw [extend_apply' _ _ _ hi,hx _ hi]
    rfl
  change probe h o O (L.product η h.fit.one h.upper X) =
    probe h o O (T.product η h.fit.one h.upper (X ∘ p))
  have hw : X ∘ p = fun i => point η (x i) := funext he
  rw [hw,hv,L.product_point,T.product_point]
  exact permutes h o hO hi _ _ (pad_nodes hp L T hc hs x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
