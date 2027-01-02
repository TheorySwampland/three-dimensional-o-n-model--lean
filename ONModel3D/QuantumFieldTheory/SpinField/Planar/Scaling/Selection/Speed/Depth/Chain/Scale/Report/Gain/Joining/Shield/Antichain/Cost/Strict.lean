module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Edge

/-! A retained ordinary child in a needed core requires one whole unit of depth in its parent. Count such children by the finite number of allowed stencil positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Translation.Placement (ancestor)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center index tile_dist index_mem)
open scoped Classical

variable {H r u δ : ℝ} {m i j : ℕ} {x y z q : Site}
    {U V Y Z Q : Finset Site}
local notation "W₀" => (width m : ℝ)

set_option maxHeartbeats 800000

variable {c : ℝ}

open Precision.Circuit.Roster (Core coreSites)
open Letter.Period.Magnetic.Packing (Grid)
open Calibration.Parent (address)
variable {J : Finset (Grid m)}

theorem in_parent (hc : Core H J) (hH : 1 ≤ H) (i : ℕ) (q : Site) :
    ((U ∩ J.image (address q)).card : ℝ) * W₀^i ≤ J.card * high m i (i+1) q U := by
  rcases (U ∩ J.image (address q)).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) high_nonneg
  obtain ⟨x,hx⟩ := he
  obtain ⟨hU,hd⟩ := mem_inter.mp hx
  obtain ⟨d,hJ,rfl⟩ := mem_image.mp hd
  have hb : 0 < W₀ := Nat.cast_pos.mpr (width_pos m)
  exact mul_le_mul (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans card_image_le))
    ((child_depth hc hH q hJ).trans (high_at hU)) (pow_pos hb i).le (Nat.cast_nonneg _)

theorem in_core (hc : Core H J) (hH : 1 ≤ H) (i : ℕ) (U Q : Finset Site) :
    ((U ∩ coreSites J Q).card : ℝ) * W₀^i ≤ J.card * potential m i (i+1) Q U := by
  have hsub : U ∩ coreSites J Q ⊆ Q.biUnion (fun q => U ∩ J.image (address q)) := by
    intro x hx
    obtain ⟨hU,hx⟩ := mem_inter.mp hx
    obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hU,hx⟩⟩
  have hh : ((U ∩ coreSites J Q).card : ℝ) ≤
      ∑ q ∈ Q, ((U ∩ J.image (address q)).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
  have hb : 0 < W₀ := Nat.cast_pos.mpr (width_pos m)
  refine (mul_le_mul_of_nonneg_right hh (pow_pos hb i).le).trans ?_
  rw [sum_mul,potential,mul_sum]
  exact sum_le_sum fun q _ => in_parent hc hH i q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
