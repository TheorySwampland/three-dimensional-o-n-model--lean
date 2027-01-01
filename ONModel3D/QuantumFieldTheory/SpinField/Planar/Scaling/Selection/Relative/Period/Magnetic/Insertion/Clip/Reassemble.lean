module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Compute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Score
import Mathlib.Tactic.Abel

/-! A rooted cutoff with an arbitrary inverse variation has the clipped limit of exactly the pins active in the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Network.Flow.Joint.Density (pointSet indexed tipAt)
open Flow.Room (slot_eq)
open Filter MeasureTheory
open Flow.Mark (Leg)
open scoped Classical
variable {ι : Type}

open Weak (Approach peel)
open Joint.Density (Sums)
open Joint.Density.Annulus (Total total)

variable [Fintype ι] (e : Pins w ι)
    {J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (D₁ : Matrix κ κ J)
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    {Z : Family → J} (hz : b.Printed L D F Z) (hw : Proper F w)
    {E : Set (Point 2)} {m δ c : J} {u : ι → J}
local notation "I" => Chain.field b L D D₁ K F
local notation "P₀" => (fun i => peel (Prod.fst (e.unit i)) (F.pit N (e.unit i)) F.ratio.val)

include hf he hp hz hw

theorem reassemble (hm : MeasurableSet E) (hs : ∀ i, holes F N e.unit i ⊆ E)
    (hr : Total (smooth F N e.unit E) (I w) c)
    (ht : ∀ i j, Total (P₀ i j) (I w) (total (P₀ i j) (I w)))
    (hu : ∀ i, Sums (fun j => total (P₀ i j) (I w) - m * Z w) (u i + δ * Z w))
    (hc : ∀ j y, y ∈ E → score (charge F N j y) w = ∑ i, charge F N j y (w.2 (e.pos i)).pin)
    (d : J) (C : ℕ → Point 2 → Matrix κ κ J) :
    Approach E (fun j y => Chain.root b L
      (test (charge F N j y) L (K y) (j • m + δ + d)) D y (C j y) (F := F) w)
      (c + ∑ i, u i - Fintype.card ι • (d * Z w)) := by
  refine (region (disjoint_pin hf hw e N) hs hm hr ht hu d).congr ?_
  exact Eventually.of_forall (fun j => (ae_restrict_mem hm).mono fun y hy =>
    (compute e b L K D D₁ hf he hp hz hw (C j y)
      (fun t => t • m + δ + d) j (hc j y hy)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
