module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region

/-!
# Smooth plateaus

A compact set inside an open set carries a smooth function which is one
near the compact set and supported in the open set.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace



/-- A smooth plateau between a compact set and an open set around it. -/
theorem exists_plateau {A U : Set (Point 2)} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ U ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
      ∀ᶠ x in 𝓝ˢ A, g x = 1 := by
  obtain ⟨t, ht, hAt, htU⟩ := exists_compact_between hA hU hAU
  obtain ⟨g, hg, hg', hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) (modelWithCornersSelf ℝ (Point 2)) hA.isClosed hAt
  have hs : tsupport ⇑g ⊆ t := closure_minimal (fun x hx => by
    by_contra hn
    exact hx (hg' x hn)) ht.isClosed
  have hc : HasCompactSupport ⇑g := ht.of_isClosed_subset (isClosed_tsupport _) hs
  exact ⟨hc.toSchwartzMap g.contMDiff.contDiff, hc, hs.trans htU, fun x => (hb x).1,
    fun x => (hb x).2, hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
