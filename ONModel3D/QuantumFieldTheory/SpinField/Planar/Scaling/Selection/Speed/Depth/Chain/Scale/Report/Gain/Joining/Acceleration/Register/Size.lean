module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Title
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge fifty-four children to each occupied parent of a large
support. Each child pays at most twenty-seven times because all
charging parents lie in its neighboring unit box. -/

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

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Precision.Count (patch mem_patch)

theorem large_card (h : Connected H X) (hH : 0 ≤ H) (hb : 54*H ≤ width m)
    (hc : 54 ≤ X.card) : 2*(X.image (Block.index 0 m)).card ≤ X.card := by
  let R := fun y x : Site => ‖y-Block.index 0 m x‖ ≤ 1
  let Y := X.image (Block.index 0 m)
  have ha (y) (hy : y ∈ Y) : 54 ≤ (X.bipartiteAbove R y).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have he := h.patch_card hH hx 54
    rw [min_eq_left hc] at he
    refine he.trans (card_le_card ?_)
    intro z hz
    obtain ⟨hz,hxz⟩ := mem_patch.mp hz
    norm_num at hxz
    exact (mem_bipartiteAbove R).mpr ⟨hz,
      Block.tile_near (Block.index_mem _ _ _) (Block.index_mem _ _ _) (hxz.trans hb)⟩
  have hd (x) (_hx : x ∈ X) : (Y.bipartiteBelow R x).card ≤ 27 := by
    let z := Block.index 0 m x
    have he : Y.bipartiteBelow R x ⊆ (box 1).image (fun i => i+z) := by
      intro i hi
      have hh : ‖i-z‖ ≤ 1 := ((mem_bipartiteBelow R).mp hi).2
      exact mem_image.mpr ⟨i-z,Critical.mem_box_norm.mpr (by simpa only [Nat.cast_one] using hh),
        sub_add_cancel _ _⟩
    exact ((card_le_card he).trans card_image_le).trans (by rw [box_card]; norm_num)
  have he : Y.card • (54:ℕ) ≤ X.card • (27:ℕ) :=
    card_nsmul_le_card_nsmul R (fun y hy => by simpa using ha y hy)
      (fun x hx => by simpa using hd x hx)
  rw [smul_eq_mul,smul_eq_mul] at he
  change 2*Y.card ≤ _
  omega

theorem title_card (h : Connected H X) (hH : 0 ≤ H) (hb : 54*H ≤ width m)
    (hX : 2 ≤ X.card) : 2*(title m X).card ≤ X.card := by
  rw [title]
  split
  · simpa only [card_singleton,mul_one] using hX
  rename_i hn
  exact large_card h hH hb (by omega)

theorem Packet.output_card (h : Packet H D) (hH : 0 ≤ H) (hb : 54*H ≤ width m) :
    2*(output m D).card ≤ D.card + size D := by
  have he (X) (hX : X ∈ D) : 2*(title m X).card ≤ 1+X.card := by
    have hh := h.connected X hX
    rcases le_or_gt 2 X.card with hk|hk
    · exact (title_card hh hH hb hk).trans (Nat.le_add_left _ _)
    have hp := card_pos.mpr hh.1
    rw [title,ite_eq_left (by omega),card_singleton]
    omega
  refine (Nat.mul_le_mul_left 2 (card_biUnion_le (s := D) (t := title m))).trans ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum he).trans_eq ?_
  simp [size,sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
