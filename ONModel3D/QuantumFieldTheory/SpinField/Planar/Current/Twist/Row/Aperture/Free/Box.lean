module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free.Induced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Trial

/-! A free box is an induced subgraph of a sufficiently large periodic
cube. The translated observation ball is covered by the same embedding
whenever the physical test has room in the box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free

open NonGaussian StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open PhaseDiagram.Threshold (Side Cube project)
open Scaling.Thermal.Length
open Region (vertex place position place_position position_place mem_iff)
open Critical (mem_box_norm)
open Bridge (response freeGraph)

variable {P : Side} {N r R : ℕ} {o : Cube P} {z : Site} {q : ↥(box N) → ℝ}
    {Q : Cube P → ℝ}

theorem induced (hp : 2*(N+1) < P.val) (o : Cube P) :
    Induced (freeGraph betaChi_pos.le (box N)) (Region.graph P)
      (vertex (by omega : 2*N < P.val) o) (Region.bond (by omega : 2*N < P.val) o) := by
  refine ⟨fun _ => rfl,?_,fun _ => rfl,?_⟩
  · intro e
    change place o e.val.1 + project P (Pi.single e.val.2 1) =
      place o (e.val.1 + Pi.single e.val.2 1)
    rw [place,place,map_add,add_right_comm]
  rintro ⟨x,j⟩ ⟨u,hu⟩ ⟨v,hv⟩
  change place o u.val = x at hu
  change place o v.val = x + project P (Pi.single j 1) at hv
  subst x
  have h₁ : u.val + Pi.single j 1 ∈ box (N+1) := by
    apply mem_box_norm.mpr
    refine (norm_add_le _ _).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (mem_box_norm.mp u.property) (by rw [Pi.norm_single,norm_one])
  have h₂ : v.val ∈ box (N+1) := Critical.Cut.box_subset (Nat.le_succ N) v.property
  have h₃ : u.val + Pi.single j 1 = v.val := by
    rw [← position_place hp o h₁,← position_place hp o h₂,hv]
    rw [place,place,map_add,add_right_comm]
  have he : (u.val,j) ∈ XY.Current.internalBonds (box N) := by
    refine XY.Current.mem_internal.mpr ⟨u.property,?_⟩
    change u.val + Pi.single j 1 ∈ box N
    rw [h₃]
    exact v.property
  exact ⟨⟨(u.val,j),he⟩,rfl⟩

variable {hp : 2*N < P.val}

theorem translated (hc : Linear.Clear q z R) (hr : r ≤ R) (i : Site) (hi : i ∈ box r) :
    vertex hp o (Arrival.place N z i) = place (place o z) i := by
  change place o (Arrival.place N z i).val = _
  rw [Arrival.place_eq hc.room _ (Critical.Cut.box_subset hr hi),add_comm,Region.place_add]

theorem cover (hc : Linear.Clear q z R) (hr : r ≤ R)
    (y : Cube P) (hy : y ∈ ball r (place o z)) :
    ∃ x : ↥(box N), Arrival.cube z r x ∧ vertex hp o x = y := by
  have h := mem_iff.mp hy
  refine ⟨Arrival.place N z (position (place o z) y),?_,?_⟩
  · rw [Arrival.cube,Arrival.place_eq hc.room _ (Critical.Cut.box_subset hr h),add_sub_cancel_left]
    exact h
  rw [translated hc hr _ h,place_position]

theorem outside (hc : Linear.Clear q z R) {a : ↥(box N)} (ha : ¬Arrival.cube z R a) :
    vertex hp o a ∉ ball R (place o z) := by
  intro h
  obtain ⟨x,hx,he⟩ := cover (hp := hp) hc le_rfl _ h
  exact ha ((vertex hp o).injective he ▸ hx)

theorem inside (hs : 2*r < P.val) {a : ↥(box N)} (ha : Arrival.cube z r a) :
    vertex hp o a ∈ ball r (place o z) := by
  have h := Region.place_mem hs (place o z) (show a.val-z ∈ box r from ha)
  rw [← Region.place_add,sub_add_cancel] at h
  exact h

theorem fresh (hc : Linear.Clear q z R) (he : Extension (vertex hp o) q Q) :
    Fresh (ball R (place o z)) Q := by
  have h := he.bounds hc.nonneg hc.upper
  refine ⟨h.1,h.2,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := cover (hp := hp) hc le_rfl y hy
  exact (he.value x).trans (hc.intact x hx)

theorem mean (h : Induced (freeGraph betaChi_pos.le (box N)) (Region.graph P)
      (vertex hp o) (Region.bond hp o))
    (hc : Linear.Clear q z R) (he : Extension (vertex hp o) q Q)
    (hr : r ≤ R) (a : ↥(box N)) :
    Jump.mean (Region.graph P) Q (place (place o z)) (box r) (vertex hp o a) =
      Linear.mean betaChi_pos.le q a z r := by
  unfold Jump.mean Linear.mean
  refine congrArg (· / ((box r).card:ℝ)) (Finset.sum_congr rfl fun i hi => ?_)
  rw [← translated (hp := hp) hc hr _ hi,← h.response he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free
