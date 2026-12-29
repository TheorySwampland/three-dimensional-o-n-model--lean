module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Basis.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moving open rectangular holes with room for the reset collars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set Filter Metric
open Contact (squareUnion squareUnion_open)
open Recovery.Plane.Contact (collarOuter thickening_squareUnion_closure)
open scoped Topology Classical

/-- A finite grid shape with a core and a collar controlled by a common scale. -/
structure Halo where
  centers : Finset ℂ
  size : ℝ
  pos : 0 < size

def Tile.halo (P : Tile) : Halo := ⟨{P.z},P.d,P.pos⟩

namespace Halo

def hole (b : Halo) (t : ℝ) := squareUnion b.centers ((3/2-t/4)*b.size)

def outer (b : Halo) (t : ℝ) := collarOuter b.centers b.size t

theorem hole_open (b : Halo) (t : ℝ) : IsOpen (b.hole t) := squareUnion_open _ _

theorem outer_open (b : Halo) (t : ℝ) : IsOpen (b.outer t) := squareUnion_open _ _

theorem enters (b : Halo) {s t d : ℝ} (hd : d ≤ (t-s)/4*b.size) :
    thickening d (closure (b.hole t)) ⊆ b.hole s := by
  apply thickening_squareUnion_closure
  convert hd using 1
  ring

theorem exits (b : Halo) {s t d : ℝ} (hd : d ≤ (t-s)/4*b.size) :
    thickening d (closure (b.outer s)) ⊆ b.outer t := by
  apply thickening_squareUnion_closure
  convert hd using 1
  ring

theorem bounds (b : Halo) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    closure (squareUnion b.centers b.size) ⊆ b.hole t ∧
    closure (b.hole t) ⊆ b.outer t ∧
    closure (b.outer t) ⊆ squareUnion b.centers (2*b.size) := by
  have h := b.pos
  refine ⟨Recovery.Plane.Contact.closure_squareUnion_subset _ ?_,
    Recovery.Plane.Contact.closure_squareUnion_subset _ ?_,
    Recovery.Plane.Contact.closure_squareUnion_subset _ ?_⟩
  · simpa only [one_mul] using
      mul_lt_mul_of_pos_right (show (1:ℝ) < 3/2-t/4 by linarith only [ht.2]) h
  · exact mul_lt_mul_of_pos_right (by linarith only [ht.1]) h
  · exact mul_lt_mul_of_pos_right (by linarith only [ht.2]) h

end Halo

theorem Tile.bounds (P : Tile) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    closure P.small ⊆ P.halo.hole t ∧ closure (P.halo.hole t) ⊆ P.halo.outer t ∧
      closure (P.halo.outer t) ⊆ P.large := by
  simpa only [Tile.halo,Tile.small,Tile.large,squareUnion,Finset.mem_singleton,
    iUnion_iUnion_eq_left] using P.halo.bounds ht

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
