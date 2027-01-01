module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Observe

/-! Retain all existing cuts in the inner state during an arbitrary outward radial expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Mark
open Mark.Book (sphere)
open Room
open scoped Classical Matrix

namespace Wall

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {F : Frame κ} {N : Tuning κ} {Z : Family → J}
    {w v O : Family} {g : Sphere} (hf : Fit F) (h : b.Printed L D F Z)

include hf h in
theorem outer_state (he : Enclosure F w g) (n : ℕ) :
    Z (join w (ring g n)) = L (b.packet L D F.ratio g (b.state L D F w) n) := by
  rw [b.state_eq L D h (he.wrap n).legal (he.wrap n).tuned,wrap b L D hf he]

include hf h in
theorem crown_state (p : Slot.Placement F (1/3)) (he : Enclosure F w g)
    (i : Fin F.ends.count) (n : ℕ) :
    Z (join w (F.crown i ((w,g),n))) =
      L (Mark.word J ((F.ends.outer i).at F.ends.unit (sphere F.ratio g n)) *
        b.packet L D F.ratio g (b.state L D F w) n) := by
  have hu : sphere F.ratio g n = top F.ratio g n :=
    Prod.ext rfl (Subtype.ext (top_val _ _ _).symm)
  have ht := clear_outer hf p (power_top he.power n) i
  have hn : Tree.nodes (join w (F.crown i ((w,g),n))) =
      Tree.nodes ((F.ends.outer i).at F.ends.unit (top F.ratio g n)) ∪
        Tree.nodes (join w (ring g n)) := by
    change Tree.nodes (join w (reachOut F.ratio F.ends.unit (F.ends.outer i)
      (bottom F.ratio g 1) n)) = _
    rw [crown_eq,Tree.nodes_join,Tree.nodes_join,Tree.nodes_join w (ring _ _)]
    ac_rfl
  rw [pair hf h ht (Pattern.plain _ _ _) (he.local_at hf n) (he.wrap n)
    (he.crown hf p i n) hn,wrap b L D hf he,hu]

variable (he : F.ends = b.ends) (p : Slot.Placement F (1/3))

include he hf h p in
theorem crowns_state (e : Enclosure F w g) (i : κ) (n : ℕ) :
    L (b.rear J (sphere F.ratio g n) i * b.packet L D F.ratio g (b.state L D F w) n) =
      Annulus.crown F Z (w,g) n i := by
  rw [rear he,Finset.sum_mul,map_sum,Annulus.crown]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc,map_smul,smul_eq_mul,crown_state hf h p e,Algebra.smul_def]

include he hf h p in
theorem outside_state (e : Enclosure F w g) (R : Space J →ₗ[J] J) (n : ℕ) :
    R (b.state L D F w) = R (b.packet L D F.ratio g (b.state L D F w) n) +
      ∑ j ∈ Finset.range n, ∑ i,
        R (b.front J (sphere F.ratio g j) i) * D (Annulus.crown F Z (w,g) j) i := by
  have he' (j) : (fun k => L (b.rear J (sphere F.ratio g j) k *
      b.packet L D F.ratio g (b.state L D F w) j)) = Annulus.crown F Z (w,g) j :=
    funext fun i => crowns_state hf h he p e i j
  rw [remote b L D F R (b.state L D F w) g n]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [he' j]

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
