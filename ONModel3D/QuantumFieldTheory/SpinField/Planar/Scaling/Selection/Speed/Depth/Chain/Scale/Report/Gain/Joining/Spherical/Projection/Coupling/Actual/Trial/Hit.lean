module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Booking

/-! At a single point the hard allocation depends only on the set of
active item and pole pairs, including in the presence of repeated labels. -/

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


def hits (d : Item × Atlas.Space → Set Atlas.Space) (v : Graph) (x : Atlas.Space) :=
  {a | 0 < inventory v a ∧ x ∈ d a}

theorem hit_iff {a : Item × Atlas.Space} :
    a ∈ hits d v x ↔ ∃ j, entry v j = a ∧ x ∈ d (entry v j) := by
  change (0 < inventory v a ∧ x ∈ d a) ↔ _
  rw [Spherical.Pressure.Convolution.inventory_card,Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨j,rfl⟩⟩,hj⟩
    exact ⟨j,rfl,hj⟩
  rintro ⟨j,rfl,hj⟩
  exact ⟨⟨⟨j,rfl⟩⟩,hj⟩

theorem booking_hit : x ∈ booking s d r c v i ↔
    (x ∈ s i ∧ hits d v x = ∅) ∨
    ∃ a ∈ hits d v x, c a = i ∧ ∀ b ∈ hits d v x,
      priority r a ≤ priority r b ∧ (priority r a = priority r b → c a ≤ c b) := by
  rw [booking,mem_reserve]
  refine or_congr (and_congr Iff.rfl ?_) ?_
  · constructor
    · intro h
      refine Set.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
      obtain ⟨j,_,hj⟩ := hit_iff.mp ha
      exact h j hj
    intro h j hj
    have ha : entry v j ∈ hits d v x := hit_iff.mpr ⟨j,rfl,hj⟩
    rw [h] at ha
    exact ha
  constructor
  · rintro ⟨j,hj,h⟩
    refine ⟨entry v j,hit_iff.mpr ⟨j,rfl,h.1⟩,hj,?_⟩
    intro b hb
    obtain ⟨k,rfl,hk⟩ := hit_iff.mp hb
    exact h.2 k hk
  rintro ⟨a,ha,hc,h⟩
  obtain ⟨j,rfl,hj⟩ := hit_iff.mp ha
  exact ⟨j,hc,hj,fun k hk => h _ (hit_iff.mpr ⟨k,rfl,hk⟩)⟩

theorem booking_same (h : hits d v x = hits d w x) :
    x ∈ booking s d r c v i ↔ x ∈ booking s d r c w i := by
  rw [booking_hit,booking_hit,h]

theorem hits_add {u : Graph} (h : inventory v = inventory w + inventory u) :
    hits d v x = hits d w x ∪ hits d u x := by
  ext a
  change (0 < inventory v a ∧ x ∈ d a) ↔ (0 < inventory w a ∧ x ∈ d a) ∨
    (0 < inventory u a ∧ x ∈ d a)
  rw [h,Pi.add_apply]
  constructor
  · rintro ⟨h',hx⟩
    have : 0 < inventory w a ∨ 0 < inventory u a := by omega
    exact this.elim (fun hw => .inl ⟨hw,hx⟩) (fun hu => .inr ⟨hu,hx⟩)
  rintro (⟨h',hx⟩|⟨h',hx⟩) <;> exact ⟨by omega,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
