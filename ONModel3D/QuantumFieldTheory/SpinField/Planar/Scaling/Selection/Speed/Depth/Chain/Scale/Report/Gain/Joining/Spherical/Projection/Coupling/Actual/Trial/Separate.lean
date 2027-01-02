module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Hit

/-! A separated graph cannot change a cell that avoids its protected
regions and does not receive one of its labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution (entry inventory reorder_of_inventory)

variable {I : Type} [LinearOrder I] {s : I → Set Atlas.Space}
    {v w : Graph} {x : Atlas.Space} {i : I}
    {d : Item × Atlas.Space → Set Atlas.Space} {r : Item × Atlas.Space → ℝ}
    {c : Item × Atlas.Space → I}


variable {u : Graph}

theorem booking_separate (h : inventory v = inventory w + inventory u)
    (ht : ∀ b, c (entry u b) ≠ i)
    (hd : ∀ b, Disjoint (d (entry u b)) (s i))
    (ha : ∀ a b, c (entry w a) = i → Disjoint (d (entry u b)) (d (entry w a))) :
    booking s d r c v i = booking s d r c w i := by
  ext y
  by_cases hh : ∃ b, y ∈ d (entry u b)
  · obtain ⟨b,hb⟩ := hh
    have hs := Set.disjoint_left.mp (hd b) hb
    have hw : ∀ a ∈ hits d w y, c a ≠ i := by
      intro a h' hi
      obtain ⟨k,rfl,hk⟩ := hit_iff.mp h'
      exact Set.disjoint_left.mp (ha k b hi) hb hk
    have hu : ∀ a ∈ hits d u y, c a ≠ i := by
      intro a h'
      obtain ⟨k,rfl,_⟩ := hit_iff.mp h'
      exact ht k
    rw [booking_hit,booking_hit,hits_add h]
    constructor
    · rintro (⟨h',_⟩|⟨a,h',hi,_⟩)
      · exact (hs h').elim
      rcases h' with h'|h'
      · exact (hw a h' hi).elim
      exact (hu a h' hi).elim
    rintro (⟨h',_⟩|⟨a,h',hi,_⟩)
    · exact (hs h').elim
    exact (hw a h' hi).elim
  refine booking_same ?_
  rw [hits_add h]
  have he : hits d u y = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun a h' => ?_
    obtain ⟨k,_,hk⟩ := hit_iff.mp h'
    exact hh ⟨k,hk⟩
  rw [he,Set.union_empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
