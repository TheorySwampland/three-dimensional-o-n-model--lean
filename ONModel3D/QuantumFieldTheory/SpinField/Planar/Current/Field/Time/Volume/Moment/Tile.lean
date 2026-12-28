module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Frame

/-! Disjoint subcells partition the observation set. Incoming mass
is summed once, even for a subcell cut by the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Bridge.Chain (see)
open Bridge.Chain.Adaptive (axisStep tile tiles)
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain state)
open Relative.Probe (frame base)
open Relative (duration duration_pos block)
open Bridge.Chain.Adaptive (tileIndex index_mem mem_tile_index tile_sub)
open Long.Cone.Calm (tile_index_eq)

variable {S : Arrival} {k i n : ℕ} {D : Finset Site} {o : Site}

theorem split_cells (hd : D ⊆ block o (i+n)) (w : Site → ℝ) :
    ∑ x ∈ D, w x = ∑ g ∈ tiles n, ∑ x ∈ tile o i g ∩ D, w x := by
  have he : (tiles n).biUnion (fun g => tile o i g ∩ D) = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hg).2
    intro hx
    exact Finset.mem_biUnion.mpr ⟨tileIndex o i x, index_mem (hd hx),
      Finset.mem_inter.mpr ⟨mem_tile_index _ _ _,hx⟩⟩
  rw [← Finset.sum_biUnion, he]
  intro g _ g' _ h
  refine Finset.disjoint_left.mpr fun x hx hx' => h ?_
  exact (tile_index_eq (Finset.mem_inter.mp hx).1).symm.trans
    (tile_index_eq (Finset.mem_inter.mp hx').1)

theorem cell_inside (h : i+n = 5+k) (o : Site) {g : Site} (hg : g ∈ tiles n) :
    tile (base o k) i g ⊆ frame o k := by
  rw [frame, ← h]
  exact tile_sub hg

theorem Intact.mass_cells (u : Intact S k) (h : i+n = 5+k) :
    (∑ g ∈ tiles n, Relative.mass (law S) (tile (base S.o k) i g)) ≤ S.row k := by
  rw [← u.mass, frame, ← h]
  exact Volume.tile_sum (f := Relative.incoming (law S)) (fun _ => measureReal_nonneg) _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
