module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Gap

/-! Average over the offsets of the tiling and leave a boundary strip for
each offset, os/vector/surface.md, lines 42–52. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter LayerChain

theorem sum_centers (k : Fin 3) (b m : ℕ) (F : Site → ℝ) :
    (∑ y ∈ face k b, ∑ x ∈ centers k b m, F (y+x)) =
      ∑ z ∈ face k (radius b m), F z := by
  rw [Finset.sum_comm, ← tile_cover k b m,
    Finset.sum_biUnion (fun x hx y hy hxy => tile_disjoint k b m x hx y hy hxy)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [move, Finset.sum_map]
  exact Finset.sum_congr rfl fun y _ => congrArg F (add_comm y x)

def index (b L : ℕ) : ℕ := (L-2*b)/(2*b+1)

theorem tendsto_index (b : ℕ) : Tendsto (index b) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n*(2*b+1) + 2*b)] with L hL
  exact (Nat.le_div_iff_mul_le (show 0 < 2*b+1 by omega)).mpr (by omega)

theorem index_bounds (b L : ℕ) (hL : 2*b ≤ L) :
    radius b (index b L) + b ≤ L ∧ L ≤ radius b (index b L) + 3*b := by
  have he := Nat.mod_add_div (L-2*b) (2*b+1)
  have hl := Nat.mod_lt (L-2*b) (show 0 < 2*b+1 by omega)
  unfold radius index
  omega

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
