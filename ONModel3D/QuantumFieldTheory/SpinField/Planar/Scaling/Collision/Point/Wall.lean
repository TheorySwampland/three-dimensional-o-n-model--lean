module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Wall.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Held

/-! Lattice reflection of a packet preserves the probability of a tie.
The reflected locations carry a one-mesh error. A strictly positive
gap of each limiting point suffices to place all the supports on the
correct side of the rounded wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point unit unit_zero)
open Replica.Free (Dose mirrorDose mirrorDose_apply)
open Collision.Ring (Wall side)
open scoped Topology

theorem near_mirror (w : Wall) (n : ℕ) (δ : ℝ) (u v : Dose) :
    near n δ (mirrorDose w.axis (w.height n) u) (mirrorDose w.axis (w.height n) v) =
      near n δ u v := by
  rw [near,near,sum_mirrorDose]
  refine congrArg (sum u) (funext fun i => ?_)
  rw [sum_mirrorDose]
  refine congrArg (sum v) (funext fun j => ?_)
  rw [← w.dist_flip n i j]
  rfl

theorem Picks.unmirror (w : Wall) (n : ℕ) {U : List Dose} {p : List Site}
    (hp : Picks (U.map (mirrorDose w.axis (w.height n))) p) : Picks U (p.map (w.flip n)) := by
  rw [Picks,List.forall₂_map_left_iff] at hp
  rw [Picks,List.forall₂_map_right_iff]
  refine hp.imp fun v i hi => ?_
  rw [Finsupp.mem_support_iff,mirrorDose_apply] at hi
  exact Finsupp.mem_support_iff.mpr hi

variable {L : Filter Stage} {P : Stage → List Dose} {X : List (Point 2)}

theorem Packet.mirror (hp : Packet L P X) (hl : L ≤ fine) (w : Wall) :
    Packet L (fun a => (P a).map (mirrorDose w.axis (w.height a.2))) (X.map w.mirror) where
  length := hp.length.mono fun _ ha => by simp only [List.length_map,ha]
  prob := by
    filter_upwards [hp.prob] with a ha v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact (ha u hu).mirror _ _
  located ε hε := by
    filter_upwards [hp.located _ (half_pos hε),(unit_zero (mesh_limit.mono_left hl)).eventually_lt_const
      (half_pos hε)] with a ha hmesh p h
    have hh := ha _ (Picks.unmirror w a.2 h)
    rw [List.forall₂_map_left_iff] at hh
    rw [List.forall₂_map_right_iff]
    refine hh.imp fun i x hx => ?_
    have hi := w.dist_mirror a.2 (w.flip a.2 i)
    rw [w.flip_flip] at hi
    refine (dist_triangle _ (w.mirror (point a.2 (w.flip a.2 i))) _).trans_lt ?_
    rw [w.mirror_isometry.dist_eq]
    exact (add_lt_add (hi.trans_lt hmesh) hx).trans_eq (add_halves _)
  small := by
    filter_upwards [hp.small] with a ha
    exact List.pairwise_map.mpr (ha.imp fun {_ _} h => (near_mirror ..).trans_le h)

private theorem gap_support (hp : Packet L P X) (hl : L ≤ fine)
    (d : Point 2 → ℝ) (hd : ∀ x y, d x - d y ≤ dist x y) (hx : ∀ x ∈ X, 0 < d x) :
    ∀ᶠ a in L, ∀ v ∈ P a, ∀ i ∈ v.support, unit a.2 ≤ d (point a.2 i) := by
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ X, t < d x :=
    (eventually_all_finite X.finite_toSet).mpr fun x h => gt_mem_nhds (hx x h)
  obtain ⟨t,h₀,h₁⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [hp.support_near (half_pos h₀),(unit_zero (mesh_limit.mono_left hl)).eventually_le_const
    (half_pos h₀)] with a ha hmesh v hv i hi
  obtain ⟨x,hx',hi'⟩ := ha v hv i hi
  rw [dist_comm] at hi'
  linarith only [h₁ x hx',hi',hd x (point a.2 i),hmesh]

theorem Packet.inside (hp : Packet L P X) (hl : L ≤ fine) {w : Wall}
    (hw : ∀ x ∈ X, 0 < w.gap x) :
    ∀ᶠ a in L, InSet (side w.axis (w.height a.2) w.above) (P a) := by
  filter_upwards [gap_support hp hl w.gap w.gap_sub_le_dist hw] with a ha v hv i hi
  exact w.mem_side (ha v hv i hi)

theorem Packet.other (hp : Packet L P X) (hl : L ≤ fine) {w : Wall}
    (hw : ∀ x ∈ X, w.gap x < 0) :
    ∀ᶠ a in L, InSet (side w.axis (w.height a.2) (!w.above)) (P a) := by
  have hd (x y) : -w.gap x - -w.gap y ≤ dist x y := by
    rw [neg_sub_neg,dist_comm]
    exact w.gap_sub_le_dist y x
  filter_upwards [gap_support hp hl (fun x => -w.gap x) hd
    (fun x hx => neg_pos.mpr (hw x hx))] with a ha v hv i hi
  exact w.mem_other (ha v hv i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
