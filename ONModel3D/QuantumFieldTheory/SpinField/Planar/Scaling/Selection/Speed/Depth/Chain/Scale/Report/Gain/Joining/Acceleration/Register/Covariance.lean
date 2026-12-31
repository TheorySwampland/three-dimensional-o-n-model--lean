module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Transport


/-! Translation covariance of the placement. A retained graph moves
through its source sites, whereas a replacement uses the origin
site and moves through its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Critical (Spacing)
open Network Network.Flow
open Network.Flow.Slot (scale scale_lattice scale_le_one)

variable {κ : Type} {F : Frame κ} {a : ℕ}

theorem fine_shift (m : ℕ) (r : ℝ) (x z : Site) :
    fine m r (width m • z + x) = r • embed z + fine m r x := by
  have he : fine m r (width m • z) = r • embed z := by
    simpa only [Block.center,zero_add] using fine_block m r z
  rw [← he]
  simp only [fine,map_add,smul_add]

theorem zoom_move (F : Frame κ) (a m : ℕ) (H : ℝ) (z : Site)
    (D : Finset (Finset Site)) (X : Finset Site) :
    zoom F a m H (move m z D) (shift (width m • z) X) = zoom F a m H D X := by
  simp only [zoom,isolated_move]

theorem source_move (m : ℕ) (H : ℝ) (z : Site) (D : Finset (Finset Site)) (X : Finset Site) :
    source m H (move m z D) (shift (width m • z) X) =
      if Isolated m H D X then ({0} : Finset Site) else shift (width m • z) X := by
  simp only [source,isolated_move]

theorem origin_move (m : ℕ) (H r : ℝ) (z : Site) (D : Finset (Finset Site))
    (hX : X.Nonempty) :
    origin m H r (move m z D) (shift (width m • z) X) =
      if Isolated m H D X then r • embed z + origin m H r D X else origin m H r D X := by
  by_cases hi : Isolated m H D X <;> simp only [origin,isolated_move,anchor_shift _ hX,fine_shift,hi,ite_true,ite_false]

theorem Packet.ordered_origin (h : Packet H D) (m : ℕ) (r : ℝ) (z : Site) (i : Fin D.card) :
    origin m H r (Register.move m z D)
        ((h.move m z).enumerate (Fin.cast (move_card m z D).symm i)).val =
      let X := (h.enumerate i).val
      if Isolated m H D X then r • embed z + origin m H r D X else origin m H r D X := by
  rw [h.enumerate_move]
  exact origin_move _ _ _ _ _ (h.connected _ (h.enumerate i).property).1

theorem Packet.ordered_zoom (h : Packet H D) (F : Frame κ) (a m : ℕ) (z : Site)
    (i : Fin D.card) :
    zoom F a m H (Register.move m z D)
        ((h.move m z).enumerate (Fin.cast (move_card m z D).symm i)).val =
      zoom F a m H D (h.enumerate i).val := by
  rw [h.enumerate_move,zoom_move]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
