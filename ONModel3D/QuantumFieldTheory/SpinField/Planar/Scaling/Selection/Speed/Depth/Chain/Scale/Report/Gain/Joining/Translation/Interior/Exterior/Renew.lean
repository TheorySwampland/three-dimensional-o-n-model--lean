module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Wide

/-! Stop the exterior expansion at any enclosing shell strictly before the source. This permits a fixed extra distance for every template, regardless of the input word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Network.Flow.Mark (Book Space)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Room (Enclosure)
open Network.Flow.Joint.Density
open Network.Flow.Joint.Density.Annulus (crown)
open Scaling.Selection.Letter.Period.Magnetic
open Insertion
open Insertion.Tree (Branch)
open Insertion.Tree.Route (hit physical base_eq base_packet)
open scoped Classical

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (D₁ : Matrix κ κ J) (K : Point 2 → Space J →ₗ[J] J)
    {w : Flow.Family} {g : Flow.Sphere} {y : Point 2} {n : ℕ}
    {Z : Flow.Family → J} (hf : Fit F) (hZ : b.Printed L D F Z)
    (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))

local notation "I₀" => Chain.field b L D D₁ K F

set_option maxHeartbeats 950000

include hf in
theorem stopped (h : Enclosure F w g) (hy : hit y g = false)
    (hn : ∀ j < n, hit y (sphere F.ratio g j) = false) :
    I₀ w y = K y (b.state L D F w) ∧
    I₀ (Network.Flow.Frame.wrap ((w,g),n)) y =
      K y (b.packet L D F.ratio g (b.state L D F w) n) := by
  have hh := Chain.beyond b L (K y) D y D₁ hf h hy
  have hz := Chain.exterior_packet (F := F) (g := g) (Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.physical b L (K y) D D₁) y _ hh n hn
  constructor
  · rw [Chain.field_legal b L D D₁ hf K h.proper.legal,Chain.intensity,Chain.root,
      Insertion.Tree.Reading.root,Branch.openPart,hh.1,hh.2,map_zero,sub_zero,add_zero,
      base_eq b L (K y) D D₁ y hf h.proper.legal]
    rfl
  rw [Network.Flow.Frame.wrap,Chain.field_legal b L D D₁ hf K (h.wrap n).legal,
    Chain.intensity,Chain.root,Chain.wrap b L (K y) D y D₁ hf h,Insertion.Tree.Reading.root,
    Branch.openPart,hz.1,hz.2,map_zero,sub_zero,add_zero,
    base_packet,base_eq b L (K y) D D₁ y hf h.proper.legal]
  rfl

include hf hZ he hp in
theorem renew (h : Enclosure F w g) (hy : hit y g = false)
    (hn : ∀ j < n, hit y (sphere F.ratio g j) = false) :
    I₀ w y = I₀ (Network.Flow.Frame.wrap ((w,g),n)) y +
      ∑ j ∈ range n, ∑ i, K y (b.front J (sphere F.ratio g j) i) * D (crown F Z (w,g) j) i := by
  obtain ⟨h₀,h₁⟩ := stopped b L D D₁ K hf h hy hn
  rw [h₀,h₁]
  exact Wall.outside_state hf hZ he hp h (K y) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
