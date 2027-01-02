module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Gap
import Mathlib.Tactic.Linarith

/-! Padding an enclosed graph at its enclosing radius adds no gap volume at that scale. In passing from site scale to that radius only the occupied cells are counted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow Network.Flow.Room
open Network.Volume (unitVolume)
open Acceleration.Support (Carrier Fiber omega_cover)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {q : Flow.Sphere} {w : Flow.Family}
    {r u : ℝ} {X : Finset Site} {η a : Wide}

set_option maxHeartbeats 950000

theorem padded_size (hf : 2 ≤ F.protect) (h : Enclosure F w q) (i : Fin (pad w q).1) :
    QFTInfra.Foundation.radius (((pad w q).2 i).center - q.1) ≤ q.2.val/2 ∧
      ((pad w q).2 i).last F.ratio.val ≤ q.2.val := by
  cases i using Fin.addCases with
  | left i =>
    simp only [pad,Flow.join,Fin.append_left]
    have hi := h.inside i
    rw [Inside] at hi
    have hh := div_le_div_of_nonneg_left q.2.property.le (by norm_num : (0:ℝ) < 2) hf
    have hv := mul_le_mul_of_nonneg_right hf ((w.2 i).last_pos F.ratio_ge).le
    constructor
    · linarith only [hi,hh,hv,(w.2 i).last_pos F.ratio_ge]
    linarith only [hi,hh,hv,show 0 < q.2.val from q.2.property,radial_pos (w.2 i).center q.1]
  | right i =>
    change Fin 1 at i
    simp only [pad,Flow.join,Fin.append_right]
    exact ⟨(radial_zero q.1).le.trans (half_pos q.2.property).le,le_rfl⟩

theorem padded_breadth (hf : 2 ≤ F.protect) (h : Enclosure F w q) :
    breadth F.ratio.val (pad w q).2 ≤ q.2.val := by
  refine breadth_le q.2.property.le (fun i => (padded_size hf h i).2) fun i j => ?_
  refine (triangle _ q.1 _).trans ?_
  rw [radius_flip q.1]
  linarith only [(padded_size hf h i).1,(padded_size hf h j).1]

theorem padded_gap (hf : 2 ≤ F.protect) (h : Enclosure F w q) :
    gaps (pad w q).2 (breadth F.ratio.val (pad w q).2) ≤ gaps w.2 q.2.val := by
  refine (omega_mono (fun _ => Item.first_pos _) (padded_breadth hf h)).trans ?_
  refine (Slot.gaps_join w (seed q) q.2.val).trans (add_le_of_nonpos_right ?_)
  have he : gaps (seed q).2 q.2.val ≤ unitVolume*log (q.2.val/q.2.val) := by
    rw [← omega_single q.1 q.2.property le_rfl]
    exact omega_dom (z := fun _ : Fin 1 => q.1) (s := fun _ : Fin 1 => q.2.val)
      (z' := fun _ : Unit => q.1) (s' := fun _ : Unit => q.2.val)
      (fun _ => ⟨(),rfl,le_rfl⟩) (fun _ => q.2.property)
      (fun _ => q.2.property) _
  simpa only [div_self q.2.property.ne',Real.log_one,mul_zero] using he

theorem sparse_gap (hf : 2 ≤ F.protect) (h : Enclosure F w q)
    (hp : 1 ≤ G.protect) (hu : u ≤ 1) (hw : Carrier G u r X w) (hq : 2 ≤ q.2.val) :
    gaps (pad w q).2 (breadth F.ratio.val (pad w q).2) ≤
      gaps w.2 2 + X.card * (8*unitVolume) * log (q.2.val/2) := by
  have hh (i : Fin w.1) : ∃ x ∈ X, QFTInfra.Foundation.radius ((w.2 i).center - r • embed x) ≤ 2 := by
    obtain ⟨x,hx,hx'⟩ := hw.2.2 i
    refine ⟨x,hx,(Current.Multiple.radius_le_norm _).trans ?_⟩
    linarith only [hu,hx',mul_pos (one_pos.trans_le hp) ((w.2 i).last_pos G.ratio_ge)]
  exact (padded_gap hf h).trans (omega_cover (fun i => (w.2 i).first_pos) hh two_pos hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
