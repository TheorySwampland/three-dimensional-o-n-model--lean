module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.EnlargeCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Promote
import Mathlib.Tactic.Linarith

/-! Group the disjoint original supports by their exact descendants.
These supports also work away from the regular part of the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Sample Profile reach reach_enlarges reach_add)
open Reference Carrier NonGaussian
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine)
variable {B : Type} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] {m v R : ℕ}
    {ρ : Tier.Route B (Word B m)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ δ : ℝ} {o : Shield.Lattice.Space} {a : Sample B m} {p : Profile ν ρ κ δ a.depth}

open Layer (Pixel)
open Joining.Experiment (Pins)
open Recovery.Layer.Band.Tree (child child_mem child_subset index_iff extent)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile)
open LayerBridge.Exterior (read)
variable {C i : ℕ} {z : Site} {H : Word B m → Law B} {K : ℕ → Site → Word B m → Law B}

def support (a : Sample B m) : Layer.Sensor a.layout :=
  fun p => a.readers.pins.patch a.depth (a.layout.slot (.inl p))

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem disjoint (a : Sample B m) (p q : Pixel a.layout)
    (x : Site) (hp : x ∈ support a p) (hq : x ∈ support a q) : p = q := by
  have he := a.readers.disjoint.unique (a.layout.grow_separate a.separate _)
    (node a.depth p).property (node a.depth q).property hp hq
  exact Sum.inl.inj (a.layout.slot_unique (j := .inl p) (k := .inl q) rfl he)

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem supported (a : Sample B m) (H : Word B m → Law B) (K : ℕ → Site → Word B m → Law B) :
    Layer.Sensor.Reads (support a) (a.raw H K) := by
  intro z d η ξ he
  let f := fillRegion a.layout.region a.boundary
  have hf (u) : LayerBridge.Exterior.read a.layout.region (f u) = u := by
    funext j
    exact dite_eq_left j.property
  have ha := (a.restart H K).agrees
  rw [← hf η,← hf ξ,← ha _ z d,← ha _ z d]
  refine (a.reads H K).same H
    ((a.layout.grow (a.depth+1)).closed a.depth _
      ((a.layout.priced a.depth _).mpr z.property) d) ?_
  intro w hw
  change w ∈ a.readers.pins.patch a.depth ((a.layout.grow (a.depth+1)).down a.depth z.val d) at hw
  rw [a.layout.below (Nat.lt_succ_self _)] at hw
  by_cases h : w ∈ a.layout.region
  · simp only [f,fillRegion,dite_eq_left h]
    exact he ⟨w,h⟩ hw
  simp only [f,fillRegion,dite_eq_right h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

/-! On the entire central part of the accepted trial, grouping the
sensor supports gives exactly the original translated tiles. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Sample Profile reach reach_enlarges reach_add)
open Reference Carrier NonGaussian
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine)
variable {B : Type} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] {m v R : ℕ}
    {ρ : Tier.Route B (Word B m)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ δ : ℝ} {o : Shield.Lattice.Space} {a : Sample B m} {p : Profile ν ρ κ δ a.depth}

open Layer (Pixel)
open Joining.Experiment (Pins)
open Recovery.Layer.Band.Tree (child child_mem child_subset index_iff extent)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile)
open LayerBridge.Exterior (read)
variable {C i : ℕ} {z : Site} {H : Word B m → Law B} {K : ℕ → Site → Word B m → Law B}

theorem exact_patch (h : Profile.Local a p C) (hi : i ≤ a.depth)
    (hz : z ∈ box (Joining.Experiment.reach m (a.depth+1-i) C)) :
    a.readers.pins.patch i z = tile 0 (Layout.radius m p.scale (i+1)) z := by
  induction i generalizing z with
  | zero =>
    rw [Pins.patch,dite_eq_left (h.room hz)]
    refine Subset.antisymm ?_ ?_
    · intro w hw
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp hw
      rw [(h.cell z hz _ d).1] at hd
      exact child_subset 0 _ _ _ _ hd
    intro w hw
    obtain ⟨d,hd⟩ := Pins.covers (m := m) (ℓ := p.scale) hw
    exact mem_biUnion.mpr ⟨d,mem_univ _,by rw [(h.cell z hz _ d).1]; exact hd⟩
  | succ i ih =>
    have ht (d : ↥(box m)) :
        a.readers.pins.patch i ((a.layout.grow (a.depth+1)).down i z d) =
          tile 0 (Layout.radius m p.scale (i+1)) (child m z d) := by
      rw [a.layout.below (by omega)]
      refine ih (by omega) ?_
      rw [show a.depth+1-i = a.depth+1-(i+1)+1 by omega,Layout.reach_succ,
        ← index_iff,mem_tile.mp (child_mem ..)]
      exact hz
    rw [Pins.patch]
    refine Subset.antisymm ?_ ?_
    · intro w hw
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp hw
      rw [ht] at hd
      exact child_subset 0 _ _ _ _ hd
    intro w hw
    obtain ⟨d,hd⟩ := Pins.covers (m := m) (ℓ := Layout.radius m p.scale (i+1)) hw
    exact mem_biUnion.mpr ⟨d,mem_univ _,by rw [ht]; exact hd⟩

theorem central (h : Profile.Local a p C) (u : Pixel a.layout)
    (hu : a.layout.slot (.inl u) ∈ box C) :
    support a u = a.layout.pixels (Layout.radius m p.scale (a.depth+1)) (.inl u) :=
  exact_patch h le_rfl (Critical.Cut.box_subset (reach_enlarges ..) hu)

theorem radius_eq (m ℓ i : ℕ) :
    Layout.radius m ℓ (i+1) = combine (extent m i) ℓ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Layout.radius,ih,Recovery.Layer.Band.Tree.extent,Recovery.Layer.Band.Tree.combine_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

/-! The grouped input is itself an admissible one-generation scene.
Its angular region and origin are those of the full restart. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Sample Profile reach reach_enlarges reach_add)
open Reference Carrier NonGaussian
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine)
variable {B : Type} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] {m v R : ℕ}
    {ρ : Tier.Route B (Word B m)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ δ : ℝ} {o : Shield.Lattice.Space} {a : Sample B m} {p : Profile ν ρ κ δ a.depth}

open Layer (Pixel)
open Joining.Experiment (Pins)
open Recovery.Layer.Band.Tree (child child_mem child_subset index_iff extent)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile)
open LayerBridge.Exterior (read)
variable {C i : ℕ} {z : Site} {H : Word B m → Law B} {K : ℕ → Site → Word B m → Law B}

omit [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] in
theorem grouped (a : Sample B m) (hr : Regular (a.layout.grow (a.depth+1))) :
    Regular a.layout := by
  intro n x j hj d
  exact (a.layout.shifted (a.depth+1) j x d).symm.trans
    (hr _ x (a.depth+1+j) rfl d)

private theorem root_cover {L : Layout m} {t : ℕ}
    (h : box (Joining.Experiment.reach m 0 (cube o v R)) ⊆ L.leaf)
    {x : Site} (hx : dist o (loc m t 0 x) ≤ Lattice.reach v R) :
    ∃ i, L.level i = 0 ∧ x ∈ L.pixels t i := by
  have he := cube_root (m := m) (ℓ := t) (N := 0) hx
  let z : ↥(box (Joining.Experiment.reach m (0+1) (cube o v R))) :=
    ⟨index 0 t x,Critical.Cut.box_subset (reach_enlarges ..) he⟩
  let u := pixelSite (L := L) (h := 0) (C := cube o v R) h z
  refine ⟨.inl u,rfl,?_⟩
  change x ∈ tile 0 t (L.slot (.inl u))
  have hu : L.slot (.inl u) = index 0 t x :=
    pixelSite_slot (L := L) (h := 0) (C := cube o v R) h z
  rw [hu]
  exact Stress.Fixed.Construction.Mesh.Root.Block.index_mem 0 t x

private theorem loc_equal (m ℓ i : ℕ) : loc m (Layout.radius m ℓ i) 0 = loc m ℓ i := by
  simp only [loc,tick,Lattice.stride,Layout.radius]

set_option maxHeartbeats 1500000 in
theorem covers_flat (h : Profile.Local a p (cube o v R)) (hm : 0 < m) (hR : 100 ≤ R)
    (hr : Regular (a.layout.grow (a.depth+1)))
    (hg : Scene (a.layout.grow (a.depth+1)) p.scale (a.depth+1) v (8*R) o a.readers.pins) :
    Scene a.layout (Layout.radius m p.scale (a.depth+1)) 0 v R o (support a) := by
  let t := Layout.radius m p.scale (a.depth+1)
  refine ⟨⟨grouped a hr,?_⟩,a.separate,hR,hm,?_,?_,disjoint a⟩
  · exact fun x hx => root_cover (L := a.layout) (t := t) (x := x)
      (o := o) (v := v) (R := R) h.inside hx
  · intro x hx
    rw [loc_equal] at hx
    rw [← a.layout.region_eq (a.depth+1)]
    apply hg.inside
    refine hx.trans ?_
    unfold Shield.Lattice.reach
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) R]
  intro u hu
  exact central h u (cube_slot (L := a.layout) (i := .inl u) (ℓ := t) (N := 0) (v := v) (R := R) (o := o) le_rfl hu)

theorem ground (hm : 0 < m) (hR : 100 ≤ R)
    (hr : Regular (a.layout.grow (a.depth+1)))
    (hf : Profile.Ready a p 0 (cube o v (8*R)))
    (h : Profile.Local a p (cube o v R)) :
    Scene a.layout (Layout.radius m p.scale (a.depth+1)) 0 v R o (support a) :=
  covers_flat h hm hR hr
    (shallow hm (by omega) hr hf (fun _ _ => ρ.kernel)).scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
