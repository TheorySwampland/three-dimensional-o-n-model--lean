module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A parent-scale ball meets only a cubic number of fine cells.
The bound comes from the exact subdivision, with no ambient
dimension loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Filter Finset Real
open scoped Topology Classical

variable {n b : ℕ}

theorem neighbors (A : ℝ) :
    ∃ M : ℕ, ∀ n > 0, ∀ b > 0, ∀ z : Space,
      (patch (n*b) z (A/n)).card ≤ M*b^3 := by
  obtain ⟨M,hM⟩ := packing (2+A)
  refine ⟨M,fun n hn b hb z => ?_⟩
  let S := patch n z ((2+A)/n)
  have hi : patch (n*b) z (A/n) ⊆
      (S ×ˢ (univ : Finset (Cell.Digit b))).map (Cell.split n b).toEmbedding := by
    intro x hx
    refine mem_map.mpr ⟨(Cell.split n b).symm x,mem_product.mpr ⟨?_,mem_univ _⟩,
      (Cell.split n b).apply_symm_apply x⟩
    change Cell.parent hb x ∈ S
    apply mem_filter.mpr
    refine ⟨mem_univ _, (dist_triangle _ x.center _).trans ?_⟩
    rw [dist_comm _ x.center,add_div]
    exact add_le_add (Cell.parent_dist hb x) (mem_filter.mp hx).2
  refine (card_le_card hi).trans ?_
  rw [card_map,card_product,card_univ]
  simpa only [Cell.Digit,Fintype.card_fun,Fintype.card_fin] using
    Nat.mul_le_mul_right (Fintype.card (Cell.Digit b)) (hM n hn z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
