module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Offset
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.FaceAverage
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Tile
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Size

/-! Discard the strip outside the translated tiling of the square.
The bound is uniform in the offset, os/vector/surface.md, lines 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open LayerChain
variable {N : ℕ+} {β : ℝ}

theorem gap_border (k : Fin 3) (b L m : ℕ) (hL : radius b m + b ≤ L)
    (hβ : 0 ≤ β) (r : ℕ) (t : ℤ) {y : Site} (hy : y ∈ face k b)
    (σ τ : SpinConfiguration N) :
    |gap k (face k L) hβ r t σ τ -
      (∑ x ∈ centers k b m, gap k (face k b) hβ r t (shift (y+x) σ) (shift (y+x) τ))| ≤
      12 * tileCost β r * (((face k L).card : ℝ) - (face k (radius b m)).card) +
      ((centers k b m).card : ℝ) * (4 * tileCost β r * rim k b) := by
  let S := move y (face k (radius b m))
  have hS : S ⊆ face k L := (move_face_subset hy _).trans (face_mono k hL)
  refine (abs_sub_le _ (gap k S hβ r t σ τ) _).trans (add_le_add ?_ ?_)
  · have hc := gap_cut k hβ hS (J := face k L \ S)
      (fun _ _ hx hn => Finset.mem_sdiff.mpr ⟨hx, hn⟩) r t σ τ
    refine (abs_sub_le _ (gap k S hβ r t σ τ + gap k (face k L \ S) hβ r t σ τ) _).trans ?_
    rw [add_sub_cancel_left]
    refine (add_le_add hc (abs_gap_le k (face k L \ S) hβ r t σ τ)).trans_eq ?_
    rw [Finset.card_sdiff_of_subset hS, Nat.cast_sub (Finset.card_le_card hS),
      show S.card = (face k (radius b m)).card from Finset.card_map _]
    ring
  · have hs (x : Site) (ω : SpinConfiguration N) : shift x (shift y ω) = shift (y+x) ω := by
      funext i
      simp only [shift, add_assoc]
    rw [show gap k S hβ r t σ τ = _ from gap_move k _ hβ r t y σ τ]
    simpa only [gap_move, hs] using gap_tile k b m hβ r t (shift y σ) (shift y τ)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
