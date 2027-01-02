module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Apart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Record only the buffer around the requested annulus. Annuli may have different centers and may surround one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter Critical
open QFTInfra.Foundation (Point)
open Network.Diagram (radius_triangle radius_distance_comm)
open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune
open scoped Classical

variable {I : Type} {p : I → Spot} {d : I → ℕ} {t : ℝ} {i j : Position d}
    {x y : Point 2}
local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

def bandRing (p : I → Spot) (d : I → ℕ) (ht : 100 ≤ t) (i : Position d) : Nest.Ring :=
  ⟨(p i.1).x,10 * reach p d t i,(Chart.sizeAt p d ht i).property⟩

def Buffered (p : I → Spot) (d : I → ℕ) (t : ℝ) : Prop :=
  ∀ ht : 100 ≤ t, (Set.univ : Set (Position d)).PairwiseDisjoint
    (fun i => (bandRing p d ht i).shell t)

theorem Buffered.restrict (hp : Buffered p d t) (ht : 100 ≤ t) (S : Finset (Position d)) :
    Nest.Separated t (bandRing p d ht) S :=
  (hp ht).subset (Set.subset_univ _)

theorem Buffered.bands (hp : Buffered p d t) (ht : 100 ≤ t) :
    (Set.univ : Set (Position d)).PairwiseDisjoint (Chart.band p d t) := by
  have ht' : 1 ≤ t := by linarith only [ht]
  have hm (i : Position d) (x : Point 2) (hx : x ∈ Chart.band p d t i) :
      Network.Volume.center x ∈ (bandRing p d ht i).shell t := by
    let a := bandRing p d ht i
    have hh : x ∈ a.zone := ⟨hx.2,hx.1⟩
    change a.hole ≤ dist _ (Network.Volume.center a.pos) ∧
      dist _ (Network.Volume.center a.pos) ≤ a.extent t
    rw [Network.Volume.dist_center]
    unfold Nest.Ring.hole
    constructor <;> linarith only [hh.1,hh.2,a.live,Nest.Ring.extent_large ht' a]
  intro i hi j hj hij
  exact Set.disjoint_left.mpr fun x hx hy =>
    Set.disjoint_left.mp (hp ht hi hj hij) (hm i x hx) (hm j x hy)

def precedence [Fintype I] (p : I → Spot) (d : I → ℕ) (t : ℝ) (i : Position d) :=
  (univ.filter fun j => reach p d t i ≤ reach p d t j).card

theorem precedence_le [Fintype I] (he : precedence p d t j ≤ precedence p d t i) :
    reach p d t i ≤ reach p d t j := by
  by_contra! h
  apply Nat.not_lt_of_ge he
  refine card_lt_card ⟨?_,?_⟩
  · exact monotone_filter_right _ fun _ _ hk => h.le.trans hk
  · intro hv
    exact h.not_ge (mem_filter.mp (hv (mem_filter.mpr ⟨mem_univ j,le_rfl⟩))).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
