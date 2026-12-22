module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Cell

/-! The translated parent block lies four to six parent lengths from every possible old endpoint. It has exactly the same number of sites as the parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short

open Filter MeasureTheory Budget Bridge Threshold Crossing
open Bridge.Prediction (region mem_region region_mono observedSites mem_observedSites)
open Relative (points block block_dist)
open Relative.Probe (points_in points_card lifted_points frame frame_inside frame_outside)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {s : Segment} {x y z : Site} {n i j N L D : ℕ}
    {a b w : ↥Λ} {q : ↥Λ → ℝ} {T Y : Finset ↥Λ}
    {K A η δ ρ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open Height.Local
variable {e : Axis} {B M : ℕ}

def front (e : Axis) (i : ℕ) (x : Site) := block (corner i x + e.shift i) i

theorem front_card (e : Axis) (i : ℕ) (x : Site) :
    (front e i x).card = (2^i)^3 := Encounter.cube_card ..

theorem mem_front : z ∈ front e i x ↔ tile i (z-e.shift i) = tile i x := by
  rw [← mem_block,front,block,block,Encounter.mem_cube,Encounter.mem_cube]
  refine forall_congr' fun j => ?_
  rw [Pi.add_apply,Pi.sub_apply]
  omega

theorem front_ahead (hz : z ∈ front e i x) : ahead e i x z := by
  simpa only [sub_add_cancel] using shifted_ahead (e := e) (mem_front.mp hz)

theorem shift_norm (e : Axis) (i : ℕ) : ‖e.shift i‖ = 5 * (2:ℝ)^i := by
  rw [Axis.shift,Pi.norm_single,Int.norm_eq_abs]
  split <;> push_cast <;> simp

theorem front_separation (hz : z ∈ front e i x) (hy : tile i y = tile i x) :
    4 * (2:ℝ)^i ≤ dist y z ∧ dist y z ≤ 6 * (2:ℝ)^i := by
  have h := tile_near (hy.trans (mem_front.mp hz).symm)
  have he : dist (z-e.shift i) z = 5 * (2:ℝ)^i := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,shift_norm]
  constructor
  · linarith only [he,h,dist_triangle_left (z-e.shift i) z y,dist_comm y (z-e.shift i),dist_comm y z]
  · linarith only [h,he,dist_triangle y (z-e.shift i) z]

theorem front_near (hz : z ∈ front e i x) (hy : tile i y = tile i x) :
    y-z ∈ box (8*2^i) := by
  rw [Critical.mem_box_norm,← dist_eq_norm,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_two]
  exact (front_separation hz hy).2.trans (by gcongr; norm_num)

theorem front_sub (e : Axis) (i : ℕ) (x : Site) : front e i x ⊆ region x (8*2^i) := by
  intro z hz
  rw [mem_region,Critical.mem_box_norm,← norm_neg,neg_sub,← Critical.mem_box_norm]
  exact front_near hz rfl

theorem parent_sub (i : ℕ) (x : Site) : block (corner i x) i ⊆ region x (8*2^i) :=
  (block_in x i).trans (region_mono x (by omega))

def marks (Λ : Finset Site) (e : Axis) (i : ℕ) (x : Site) := observedSites Λ (front e i x)

theorem marks_eq (hv : region x (8*2^i) ⊆ Λ) :
    points (marks Λ e i x) = front e i x :=
  lifted_points ((front_sub ..).trans hv)

theorem marks_card (hv : region x (8*2^i) ⊆ Λ) :
    (marks Λ e i x).card = (2^i)^3 := by
  rw [← points_card,marks_eq hv,front_card]

theorem marked {y : ↥Λ} (hy : y ∈ marks Λ e i x) : y.val ∈ front e i x :=
  (mem_observedSites ..).mp hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
