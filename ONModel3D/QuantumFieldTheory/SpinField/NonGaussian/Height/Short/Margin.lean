module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Block
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Transfer

/-! Transfer the height obstruction to every small block used for the marked endpoint change. Its enlarged neighborhood stays strictly in the protected forward region. -/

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
variable {R : ℕ}

theorem neighborhood (hz : z ∈ front e i x) (hr : 16 * R ≤ 2^i)
    (hy : y ∈ region z R) : ahead e i x y := by
  have ht := inside_cell i (z-e.shift i)
  rw [center_congr (mem_front.mp hz)] at ht
  have he : Inside (center i x + point (e.shift i)) ((2:ℝ)^i/2) (point z) := by
    have hh : point z = point (z-e.shift i) + point (e.shift i) := by
      rw [← point_add,sub_add_cancel]
    rw [hh]
    intro k
    rw [PiLp.add_apply,PiLp.add_apply,add_sub_add_right_eq_sub]
    exact ht k
  have h : 16 * (R:ℝ) ≤ 2^i := by exact_mod_cast hr
  exact (he.trans (near hy)).mono (by linarith only [h])

theorem near_parent (hz : ahead e i x z) : z ∈ region x (9 * 2^i) := by
  refine inside_region (((inside_cell i x).symm.trans hz.parent).mono ?_)
  push_cast
  linarith only [show 0 < (2:ℝ)^i by positivity]

theorem unchanged {p : ↥Λ → ℝ}
    (h : Intact q x (M*2^i)) (hM : 9 ≤ M)
    (hr : 16*B ≤ 2^j) (hj : j ≤ i)
    (hp : ∀ z : ↥Λ, ahead e i x z.val → p z = q z) :
    Relative.Protected p (marks Λ e i x) (B*2^(i-j)) := by
  have hh : 16 * (B*2^(i-j)) ≤ 2^i := by
    rw [← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ hr).trans_eq ?_
    rw [← pow_add,Nat.add_sub_of_le hj]
  have hi := h.mono (Nat.mul_le_mul_right (2^i) hM)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  have hl {u : Site} := neighborhood (y := u) (marked hw) hh
  exact ⟨fun _ hu => hi.inside (near_parent (hl hu)),
    fun _ hu => (hp _ (hl hu)).trans (hi.clean _ (near_parent (hl hu)))⟩

theorem outside (hT : points T = block (corner s.v x) s.v)
    (hy : w ∈ groupOf Subtype.val s T a) (hz : b ∈ marks Λ e s.v x) :
    (2:ℝ)^(s.v-j) ≤ dist w.val b.val := by
  have hh := same_tile hT (Finset.mem_filter.mp hy).1
  exact (dyadic_le (Nat.sub_le s.v j)).trans ((by
    linarith only [show 0 ≤ (2:ℝ)^s.v by positivity] :
      (2:ℝ)^s.v ≤ 4*(2:ℝ)^s.v).trans (front_separation (marked hz) hh).1)

theorem group_volume (a : ↥Λ) (T : Finset ↥Λ) (s : Segment) :
    (groupOf Subtype.val s T a).card ≤ (2^s.u)^3 :=
  tile_card (x := a.val) fun _ hz => (Finset.mem_filter.mp hz).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
