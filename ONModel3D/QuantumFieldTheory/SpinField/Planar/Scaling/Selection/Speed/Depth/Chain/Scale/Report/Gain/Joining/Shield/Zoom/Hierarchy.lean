module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Cubes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Reserved

/-! Integral center names can be followed at every coarser level.
A raw point cannot lie below two different stops of an antichain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter (Placement Register Mesh Cubes)
open Frontier.Letter.Physical (daughter indexDecidable stopDecidable mem_below)
open Shield.Lattice (Regular size size_pos size_later point point_eq position_mem pixel_near
  center_mem centerAt_eq loc axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile width)
open Recovery.Layer.Band.Tree (tile_combine child combine)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m j k ℓ N l r : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {x : L.Index} {z : Site} {E : Finset (ℕ × Site)}

def home (m ℓ j : ℕ) := index 0 (Experiment.Layout.radius m ℓ (j+1))

set_option maxHeartbeats 800000 in
theorem home_next (m ℓ j : ℕ) (z : Site) :
    home m ℓ (j+1) z = index 0 m (home m ℓ j z) := by
  have h : z ∈ tile 0 (combine m (Experiment.Layout.radius m ℓ (j+1)))
      (home m ℓ (j+1) z) := mem_tile.mpr rfl
  rw [tile_combine,Stress.Fixed.Construction.Mesh.Root.Block.mem_ball] at h
  symm
  apply mem_tile.mp
  rw [tile,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add]
  exact h

theorem base_pin (hl : Regular L) (hz : z ∈ L.pixels ℓ x) :
    ∃ p : Pixel L, Sum.inl p ∈ Frontier.Letter.Physical.below L x ∧ z ∈ L.pixels ℓ (.inl p) := by
  induction x using WellFounded.induction (measure L.level).wf with
  | h x ih =>
    cases x with
    | inl p => exact ⟨p,Frontier.Letter.Physical.below_self ..,hz⟩
    | inr u =>
      rw [L.partition ℓ u (hl _ _)] at hz
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp hz
      have he := L.daughter_level u d
      obtain ⟨p,hp,hz'⟩ := ih _
        (show L.level (daughter L u d) < u.val.1+1 by omega) hd
      exact ⟨p,mem_below.mpr ((Layer.Below.daughter u d).trans (mem_below.mp hp)),hz'⟩

theorem unique_stop (hl : Regular L)
    (hd : (A : Set L.Index).Pairwise fun i j => Disjoint
      (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L j))
    (hi : home m ℓ j z ∈ targets A j) (hk : home m ℓ k z ∈ targets A k) : j = k := by
  have hu {n : ℕ} (h : home m ℓ n z ∈ targets A n) :
      ∃ i : ↥L.nodes, i.val.1 = n ∧ Sum.inr i ∈ A ∧ z ∈ L.pixels ℓ (.inr i) := by
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    obtain ⟨_,hj,ht⟩ := mem_filter.mp hi
    refine ⟨i,hj,ht,?_⟩
    change z ∈ tile 0 (Experiment.Layout.radius m ℓ (i.val.1+1)) i.val.2
    rw [hj]
    exact mem_tile.mpr he.symm
  obtain ⟨i,hj,hi,ht⟩ := hu hi
  obtain ⟨u,hk,hu,hv⟩ := hu hk
  obtain ⟨p,hp,hp'⟩ := base_pin hl ht
  obtain ⟨q,hq,hq'⟩ := base_pin hl hv
  have he : (Sum.inl p : L.Index) = .inl q := Shield.Lattice.unique_pixel rfl hp' hq'
  rw [← he] at hq
  have hh : Sum.inr i = (Sum.inr u : L.Index) :=
    Classical.byContradiction fun h => disjoint_left.mp (hd hi hu h) hp hq
  exact hj.symm.trans ((congrArg (fun a : ↥L.nodes => a.val.1) (Sum.inr.inj hh)).trans hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
