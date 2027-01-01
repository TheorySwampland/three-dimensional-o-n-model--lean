module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Enclose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Husk

/-! Evaluate both possible inner ends at the same inward packet. -/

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
theorem attach (hc : ClearAt F O g) (hp : Plain O) (n : ℕ)
    (he : Enclosure F v (bottom F.ratio g n)) (hv : Plain v)
    (hw : Proper F w) (hs : w = join O (join (ring (bottom F.ratio g n) n) v)) :
    Z w = view L O (b.packet L D F.ratio (bottom F.ratio g n) (Mark.word J v) n) := by
  have hl (i) : LocalAt F.protect F.ratio.val g
      ((join v (ring (bottom F.ratio g n) n)).2 i) := by
    have ha := line_in F.ratio_ge g n
    cases i using Fin.addCases with
    | left i =>
      simp only [join,Fin.append_left]
      exact lt_of_lt_of_le ((he.inside i).localAt (of_fit hf)) ha.le
    | right i =>
      simp only [join,Fin.append_right]
      exact ring_local (of_fit hf) ha i
  rw [pair hf h hc hp hl (he.wrap n) hw (by rw [hs,Tree.nodes_join,
    Tree.nodes_join,Tree.nodes_join v,Finset.union_comm (Tree.nodes v)]),
    wrap b L D hf he,b.plain L D hf he.proper.legal hv]
  rfl

include hf h in
theorem husk (hm : Margins F N) (hc : ClearAt F O g) (hp : Plain O)
    (c : Fin 2) (n : ℕ) :
    Z (F.husk N ((O,g,c),n)) =
      view L O (b.packet L D F.ratio (F.sink n g) (Mark.word J (leafAt F N (F.sink n g) c)) n) := by
  have hs := power_bottom hc.power n
  exact attach hf h hc hp n
    ⟨leaf_proper N hs c,hs,hm.leaf_inside hf _ c⟩
    (fun _ => rfl) (hm.husk_proper hf hc c n) (hm.husk_eq O g c n)

include hf h in
theorem stem (ha : Ample F N F.bound) (p : Slot.Placement F (1/3))
    (hc : ClearAt F O g) (hp : Plain O) (c : Fin 2) (i : Fin F.ends.count) (n : ℕ) :
    Z (F.stem N i ((O,g,c),n)) = view L O
      (b.packet L D F.ratio (F.sink n g)
        (Mark.word J ((F.ends.inner i).at F.ends.unit (F.sink (n+1) g))) n) := by
  have hu : resize F.ratio (bottom F.ratio g (n+1)) = bottom F.ratio g n := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change F.ratio.val * (bottom F.ratio g (n+1)).2.val = _
    rw [bottom_step,mul_div_cancel₀ _ F.ratio.property.ne']
  have he := core_enclosure hf p (power_bottom hc.power (n+1)) i
  rw [hu] at he
  refine attach hf h hc hp n he (Pattern.plain _ _ _) (ha.stem_proper hf p hc c i n) ?_
  simp only [Frame.stem,ha.margins.core_eq,arm_eq]
  rfl

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
