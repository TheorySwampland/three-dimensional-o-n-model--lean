module

public import ONModel3D.StatisticalMechanics.LayerBridge.Wall
public import ONModel3D.StatisticalMechanics.LayerBridge.Tile
public import ONModel3D.StatisticalMechanics.LayerBridge.Speed
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In-plane neighbors beyond a tile lie in its unit rim, whose relative
area tends to zero, ising-ii/lateral.md, lines 46–55. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter LayerChain Prism
open scoped Topology

theorem tile_exterior {k : Fin 3} {x : Site} (hx : x k = 0) (b : ℕ) {B : Finset Site}
    (hB : ∀ y ∈ B, y k = 0) :
    ∀ y ∈ neighborhood (move x (face k b)), y ∈ B → y ∉ move x (face k b) →
      y ∈ move x (face k (b+1) \ face k b) := by
  intro y hy hB' hn
  obtain ⟨u, hu, he⟩ := Finset.mem_map.mp
    (PhaseDiagram.XY.Current.Packing.neighborhood_move_subset x (face k b) hy)
  change x + u = y at he
  subst y
  have hk : u k = 0 := by simpa only [Pi.add_apply, hx, zero_add] using hB _ hB'
  rw [mem_move] at hn ⊢
  have hz (S : Finset Site) : column k S 0 0 = S := by
    ext z
    rw [column_zero, mem_level, Pi.single_zero, sub_zero]
  have h := exterior_column (k := k) (L := b) (t := 0) (n := 0) (x := u)
    (by rw [hz]; exact hu) (by rw [hz]; exact hn)
  rcases Finset.mem_union.mp h with hw | hw
  · rcases Finset.mem_union.mp hw with ht | ht
    · have := ((mem_level_iff (face_flat k b)).mp ht).1
      omega
    · have := ((mem_level_iff (face_flat k b)).mp ht).1
      omega
  · rwa [wall, hz] at hw

theorem area_pos (k : Fin 3) (L : ℕ) : 0 < ((face k L).card : ℝ) := by
  rw [face_card]
  positivity

theorem tendsto_rim_div_area (k : Fin 3) :
    Tendsto (fun L : ℕ => rim k L / ((face k L).card : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℕ => 8 / ((L : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ)).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun L => div_nonneg (Nat.cast_nonneg _) (area_pos k L).le) (fun L => ?_) ht
  rw [rim, rim_card, face_card]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith only [Nat.cast_nonneg (α := ℝ) L]) _) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
