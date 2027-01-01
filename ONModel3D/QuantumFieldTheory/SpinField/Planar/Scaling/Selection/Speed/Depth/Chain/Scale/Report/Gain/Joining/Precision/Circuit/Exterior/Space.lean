module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.View

/-! The full unit sphere of an isolated child fits strictly inside its receiving parent and misses all other supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration
open Slot (Room scale Mass)
open Cluster (Scheme)
open Register (Packet Isolated fine width_real position source zoom)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Turn
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ γ : ℝ} {a m : ℕ} {η : Wide}
    {X Y : Finset Site} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (h : Room F u η γ)

include g h

theorem scale_lt : (scale F a).val < r*δ := by
  have ht := mul_le_mul_of_nonneg_left h.lower (scale F a).property.le
  linarith only [ht,g.narrow,mul_pos g.geometry.step g.geometry.slack]

theorem center_inside (x : Site) :
    ‖fine m r x - r • embed (Block.index 0 m x)‖ + (scale F a).val < r*(1/2+δ) := by
  have hm : (m:ℝ) ≤ width m/2 := by simp [width]; linarith
  have hh : ‖fine m r x - r • embed (Block.index 0 m x)‖ ≤ r/2 := by
    rw [Register.fine_center g.geometry.step,inv_mul_le_iff₀ (width_real _)]
    exact (mul_le_mul_of_nonneg_left
      ((Block.tile_dist (Block.index_mem 0 m x)).trans hm) g.geometry.step.le).trans_eq (by ring)
  linarith only [hh,scale_lt g h]

theorem clear_other (hc : Packet H D) (hi : Isolated m H D X)
    (hy : Y ∈ D) (hne : X ≠ Y) {x z : Site} (hx : x ∈ X) (hz : z ∈ source m H D Y) :
    (scale F a).val + (zoom F a m H D Y).val*u ≤
      ‖fine m r x - position F a m H r D Y z‖ := by
  obtain ⟨y,hy',he⟩ := Register.position_eq (hc.connected _ hy) hz F a r
  rw [he]
  have hh := g.geometry.spare (hi.2 _ hy hne _ hx _ hy')
  linarith only [scale_lt g h,Register.radius_le g.geometry g.narrow D Y,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
