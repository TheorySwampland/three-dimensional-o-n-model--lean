module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Joint.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Offset

/-! Each slot can be charged at its own native cutoff even as earlier slots remain in the measured graph. Only its actual marked sites contribute to the shell error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Spherical.Mixed (Graph)
open Seed.Cap.Occupied.History (Cloud)
open scoped Classical
variable {ι : Type} {S : Finset ι} {g : Graph} {h : ι → Graph} {z : Space}
    {a b : Cloud} {D L : ℝ}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History.Cloud (actual shell)
variable {t : ι → ℝ} {V : ι → Finset Site} {p : ι → Site → Space}

structure Attached (a : Cloud) (S : Finset ι) (h : ι → Graph) (t : ι → ℝ)
    (V : ι → Finset Site) (p : ι → Site → Space) (L : ℝ) : Prop where
  positive : ∀ i ∈ S, 0 < t i
  held : ∀ i ∈ S, ∀ x ∈ V i, a.Contains (p i x) (t i)
  unit : ∀ i ∈ S, ∀ x ∈ V i, ‖p i x‖ = 1
  near : ∀ i ∈ S, ∀ j, ∃ x ∈ V i, dist ((h i).point j) (p i x) ≤ L*t i


theorem Attached.restrict (ha : Attached a S h t V p L) {T : Finset ι} (ht : T ⊆ S) :
    Attached a T h t V p L :=
  ⟨fun _ hi => ha.positive _ (ht hi),fun _ hi => ha.held _ (ht hi),
    fun _ hi => ha.unit _ (ht hi),fun _ hi => ha.near _ (ht hi)⟩

theorem Attached.single (ha : Attached a S h t V p L) (hL : 0 ≤ L) (hD : (1+L)*D ≤ 1)
    (hb : ∀ i, b.Contains (a.point i) (a.height i)) (i : ι) (hi : i ∈ S) :
    (b.add (actual (h i))).cost D ≤ b.cost D +
      ((h i).gap (t i) + (V i).card * shell L) := by
  have hh (x : ↥(V i)) : b.Contains (p i x.val) (t i) := by
    obtain ⟨j,hj,he⟩ := ha.held i hi _ x.property
    obtain ⟨k,hk,hk'⟩ := hb j
    exact ⟨k,hk.trans hj,hk'.trans he⟩
  have hu (j : (actual (h i)).I) :
      ∃ x : ↥(V i), dist ((actual (h i)).point j) (p i x.val) ≤ L*t i := by
    obtain ⟨x,hx,he⟩ := ha.near i hi j
    exact ⟨⟨x,hx⟩,he⟩
  have he := Cloud.offset (p:=fun x : ↥(V i) => p i x.val) hh
    (fun x => ha.unit i hi _ x.property) hu hL (ha.positive i hi) hD
  rw [Fintype.card_coe,add_assoc] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint
end
