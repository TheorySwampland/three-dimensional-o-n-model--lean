module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Enclose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Order

/-! Read the outward chain and identify its template input with the same ladder entry. -/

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
theorem outer (he : Enclosure F w g) (hp : Plain w) (n : ℕ) :
    Z (join w (ring g n)) = L (b.packet L D F.ratio g (Mark.word J w) n) := by
  rw [b.state_eq L D h (he.wrap n).legal (he.wrap n).tuned,wrap b L D hf he,
    b.plain L D hf he.proper.legal hp]

include hf h in
theorem crown (p : Slot.Placement F (1/3)) (he : Enclosure F w g) (hp : Plain w)
    (i : Fin F.ends.count) (n : ℕ) :
    Z (join w (F.crown i ((w,g),n))) =
      L (Mark.word J ((F.ends.outer i).at F.ends.unit (sphere F.ratio g n)) *
        b.packet L D F.ratio g (Mark.word J w) n) := by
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
    (he.crown hf p i n) hn,wrap b L D hf he,b.plain L D hf he.proper.legal hp,hu]

include hf h in
set_option maxHeartbeats 800000 in
theorem bridge (p : Slot.Placement F (1/3)) (i j : Fin F.ends.count) (n : ℕ) :
    Z (F.bridge i j (n+1)) =
      Z (join (F.lowWord j) (F.crown i ((F.lowWord j,resize F.ratio Frame.unit),n))) := by
  have he := core_enclosure hf p
    (q := Frame.unit) ⟨0,(zpow_zero _).symm⟩ j
  have ht : Proper F (join (F.lowWord j)
      (F.crown i ((F.lowWord j,resize F.ratio Frame.unit),n))) := he.crown hf p i n
  have hl := Book.legal_bridge hf i j (n+1)
  rw [b.state_eq L D h hl (Book.tuned_bridge p i j (n+1)),b.state_eq L D h ht.legal ht.tuned]
  have hv : F.sink 1 (resize F.ratio Frame.unit) = Frame.unit := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (bottom F.ratio (resize F.ratio Frame.unit) 1).2.val = _
    rw [bottom_val,pow_one]
    exact inv_mul_cancel_left₀ F.ratio.property.ne' _
  have hm := b.evaluates L D hf hl
  change Tree.Evaluates _ _ _ (Tree.nodes (join
    (reachOut F.ratio F.ends.unit (F.ends.outer i) Frame.unit n) (F.lowWord j))) _ at hm
  rw [Tree.nodes_join,Finset.union_comm] at hm
  have ho := b.evaluates L D hf ht.legal
  have hnode : Tree.nodes (join (F.lowWord j)
      (F.crown i ((F.lowWord j,resize F.ratio Frame.unit),n))) =
      Tree.nodes (F.lowWord j) ∪ Tree.nodes
        (reachOut F.ratio F.ends.unit (F.ends.outer i) Frame.unit n) := by
    simp only [Tree.nodes_join,Frame.crown,hv]
  rw [hnode] at ho
  exact congrArg L (hm.unique ho hf.one F.ratio_ge)

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
