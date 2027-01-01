module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! The pointwise renewal identities for a contact insertion inside the chain and a distant insertion outside the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere

open Insertion.Tree.Route (sample physical)
open Insertion.Tree (evaluates forest)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Network.Flow.Room
variable (D₁ : Matrix κ κ J) {w O v : Family} {F g} (hf : Fit F)
local notation "T" => physical b L H D D₁
local notation "R" => sample b L H D D₁ y F

open Joint.Density
open Network.Flow.Joint.Density.Annulus (stem crown)
variable {N : Tuning κ} {Z : Family → J} (hZ : b.Printed L D F Z) (he : F.ends = b.ends)
    (p₀ : Slot.Placement F (1/3)) {n : ℕ}

include hf in
theorem husk (hm : Margins F N) (hc : ClearAt F O g) (hp : Plain O)
    (c : Fin 2) (n : ℕ) :
    R (F.husk N ((O,g,c),n)) =
      Branch.leaf (word J O) * packet T F.ratio y (F.sink n g)
        (Branch.leaf (word J (leafAt F N (F.sink n g) c))) n := by
  have hs := power_bottom hc.power n
  exact attach b L H D y D₁ hf hc hp n
    ⟨leaf_proper N hs c,hs,hm.leaf_inside hf _ c⟩
    (fun _ => rfl) (hm.husk_eq O g c n)

include hf he hZ p₀

theorem contact (ha : Ample F N F.bound) (hc : ClearAt F O g) (hp : Plain O)
    (c : Fin 2) (hy : y ∈ Joint.Density.Annulus.close F N (O,g,c) n) :
    H (word J O * word J (leafAt F N (F.sink n g) c)) =
      root b L H D y D₁ (F := F) (F.husk N ((O,g,c),n)) +
      ∑ j ∈ range n, ∑ i,
        (∑ k, F.ends.right i k • Z (F.stem N k ((O,g,c),j))) *
          D (fun k => H (b.rear J (F.sink (j+1) g) k *
            word J (leafAt F N (F.sink n g) c))) i := by
  rw [root,husk b L H D y D₁ hf ha.margins hc hp]
  have hs (i : κ) (j) := Wall.stems hf hZ he p₀ ha hc hp c i j
  simp_rw [← hs]
  exact close F b L H D y g D₁ (word J (leafAt F N (F.sink n g) c)) n (word J O)
    (hit_close (t₀ := (O,g,c)) (F := F) (N := N) (n := n) hy)

theorem exterior (hc : Enclosure F w g) (hp : Plain w)
    (hy : ∀ j < n, hit y (sphere F.ratio g j) = false) :
    H (word J w) =
      root b L H D y D₁ (F := F) (join w (ring g n)) +
      ∑ j ∈ range n, ∑ i,
        H (b.front J (sphere F.ratio g j) i) * D (crown F Z (w,g) j) i := by
  rw [root,wrap b L H D y D₁ hf hc,plain b L H D y D₁ hf hp hc.proper.legal]
  have hh := left F b L D T y g (Insertion.Tree.Route.erase_eq b L H D D₁) n hy (word J w)
  rw [Insertion.Tree.Reading.root,hh.1,hh.2,map_zero,add_zero]
  exact Wall.outside_read hf hZ he p₀ hc hp H n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
