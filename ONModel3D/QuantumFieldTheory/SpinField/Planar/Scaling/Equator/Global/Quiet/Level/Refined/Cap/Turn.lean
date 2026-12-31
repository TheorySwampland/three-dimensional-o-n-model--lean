module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Linear
import Mathlib.Tactic.Linarith

/-! The initial disk of a latitude tube is a rotated polar cap.
The same unitary fixes both states and takes the commutants along. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Filter Set Real Metric
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Shape (radius angle angle_lt_iff reading_fixed)
open Latitude
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x Ω : H} {F : ℝ → ℝ} {Δ T θ r : ℝ}
    {M : VonNeumannAlgebra H}

theorem other_fixed (U : Motion H) (hx : U x = x) (hΩ : U Ω = Ω)
    (M : VonNeumannAlgebra H) (v : ℝ) :
    other (conjugate U M) x Ω v = other M x Ω v := by
  rw [other,other,conjugate_commutant,reading_fixed U hx hΩ,reading_fixed U hx hΩ]

theorem identify_rotated (h : MirrorCap.Paired G ξ) (hx : ‖ξ T‖ = 1)
    (hr : r ∈ Ioo 0 π) (hc : cos r ≠ 0)
    (U : Motion H) (hU : U G.vacuum = G.vacuum) (hξ : U (ξ T) = ξ T)
    (he : conjugate U (planeNet G.net (ball 0 (radius r))) = M)
    (hp : excess G ξ F Δ T r = excess G ξ F Δ T (π-r)) {y : ℝ} {v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 y))
    (hb : Tendsto (fun n => balance r (v n) (other M (ξ T) G.vacuum (v n))) atTop (𝓝 0)) :
    y = capEnergy F Δ T r := by
  rw [← he] at hb
  simp only [other_fixed U hξ hU] at hb
  exact identify h hx hr hc rfl hp hv hb

private theorem first_height (ht : θ ∈ belt) {z : ℂ} (hn : 2+axis θ*z ≠ 0) :
    Latitude.height θ 0 z = cos (angle (center (-axis θ) z)) := by
  simpa using height_back ht hn 0

theorem first_disk (ht : θ ∈ belt) (hr : r ∈ widths) :
    center (axis θ) '' ball (0:ℂ) (radius r) = tube θ r 0 := by
  have hu := local_room.toZone.inside (local_room.inside hr)
  have hm : radius r < radius 1 := Corner.Shape.radius_strict hu
    ⟨one_pos,by linarith only [pi_gt_three]⟩ (by linarith only [hr.2])
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w,hw,rfl⟩
    have hw' := mem_ball_zero_iff.mp hw
    have hc := center_regular ht (hw'.trans hm).le
    have hd : 2 + axis θ * center (axis θ) w ≠ 0 := by
      simpa only [Complex.ofReal_neg,neg_mul,sub_neg_eq_add] using inverse_pole hc
    refine (mem_tube ht hr).mpr ⟨0,⟨le_rfl,le_rfl⟩,?_⟩
    rw [first_height ht hd,center_inverse hc]
    exact cos_lt_cos_of_nonneg_of_le_pi (angle_range w).1 hu.2.le ((angle_lt_iff hu).mpr hw')
  intro z hz
  have hd := tube_regular ht hr (by norm_num) hz
  have hc : 2-(-axis θ:ℝ)*z ≠ 0 := by rwa [Complex.ofReal_neg,neg_mul,sub_neg_eq_add]
  refine ⟨center (-axis θ) z,?_,by simpa only [neg_neg] using center_inverse hc⟩
  obtain ⟨s,hs,hz⟩ := (mem_tube ht hr).mp hz
  rw [le_antisymm hs.2 hs.1,first_height ht hd] at hz
  exact mem_ball_zero_iff.mpr ((angle_lt_iff hu).mp
    (lt_of_not_ge fun h => hz.not_ge
      (cos_le_cos_of_nonneg_of_le_pi hu.1.le (angle_range _).2.le h)))

theorem first_rotation (hg : Corner.Rotations G ξ) (ht : θ ∈ belt) (hr : r ∈ widths) :
    ∃ U : Motion H, U G.vacuum = G.vacuum ∧ (∀ T, U (ξ T) = ξ T) ∧
      conjugate U (planeNet G.net (ball 0 (radius r))) =
        Table.net G (θ,r) (Physical.arc 0 0 (Loop.Ratio.radius (θ,r))) := by
  obtain ⟨U,hU,hξ,hA⟩ := Corner.Angular.spin_action hg (axis θ) 2
  rw [← center_eq] at hA
  have hu := local_room.toZone.inside (local_room.inside hr)
  have hm : radius r < radius 1 := Corner.Shape.radius_strict hu
    ⟨one_pos,by linarith only [pi_gt_three]⟩ (by linarith only [hr.2])
  refine ⟨U,hU,hξ,?_⟩
  change _ = planeNet G.net (tube θ r 0)
  rw [← first_disk ht hr]
  refine hA _ isOpen_ball isBounded_ball ?_ fun z hz => denom_regular ht ?_
  · rw [first_disk ht hr]
    exact bounded_tube _ _ _
  exact (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz)).trans hm.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
