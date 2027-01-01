module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Extend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Beyond the cell scale the area is bounded by a cubic term for
one root and a quadratic shell term for each neighboring cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Reference
open Atlas
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric

namespace Registration

variable {I : Type*} {G : Gas I} {S T : Finset I} {p : I → Space}
    {h r s H L D : ℝ}


variable {J : Type*} [Fintype J] {q : J → Space} {a : J → ℝ}


def rootCost (L : ℝ) := (8*unitVolume + area.real univ)*(1+L)^3
def edgeCost (L H : ℝ) := 48*unitVolume*H*(1+L)^2

theorem envelope (hc : G.Connected S) (hp : ∀ i, ‖p i‖ = 1)
    (hz : ∀ i j, G.clash i j → dist (p i) (p j) ≤ H*s)
    (hl : 0 ≤ L) (hh : 0 ≤ H) (hs : 0 < s) (hr : s ≤ r) :
    area.real (cloud p ((1+L)*r) S) ≤
      rootCost L*r^3 + S.card*edgeCost L H*s*r^2 := by
  have hr₀ := hs.trans_le hr
  have hu := unitVolume_pos
  have hv : 0 ≤ area.real univ := measureReal_nonneg
  by_cases ht : (1+L)*r ≤ 1
  · refine (cover hc hp hz (by positivity) ht).trans ?_
    unfold rootCost edgeCost
    linarith only [show 0 ≤ area.real univ * (1+L)^3 * r^3 by positivity]
  refine (measureReal_mono (subset_univ _)).trans ?_
  refine le_add_of_le_of_nonneg ?_ (by unfold edgeCost; positivity)
  unfold rootCost
  rw [mul_assoc,← mul_pow]
  exact (le_add_of_nonneg_left (by positivity)).trans (le_mul_of_one_le_right
    (by positivity) (one_le_pow₀ (not_le.mp ht).le))

omit [Fintype J] in
theorem density (hc : G.Connected S) (hp : ∀ i, ‖p i‖ = 1)
    (hz : ∀ i j, G.clash i j → dist (p i) (p j) ≤ H*s)
    (hx : ∀ j, ∃ i ∈ S, dist (q j) (p i) ≤ L*s)
    (hl : 0 ≤ L) (hh : 0 ≤ H) (hs : 0 < s) (hr : s ≤ r) :
    Gap.density q a r ≤ rootCost L*r⁻¹ + (S.card*edgeCost L H*s)*r^(-2:ℝ) := by
  have hr₀ := hs.trans_le hr
  have he : Gap.cover q a r ⊆ cloud p ((1+L)*r) S := by
    intro x h
    obtain ⟨j,_,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,hi,hij⟩ := hx j
    refine mem_iUnion₂.mpr ⟨i,hi,mem_ball.mpr ?_⟩
    rw [add_mul,one_mul]
    exact (dist_triangle x (q j) (p i)).trans_lt (add_lt_add_of_lt_of_le
      (mem_ball.mp hj) (hij.trans (mul_le_mul_of_nonneg_left hr hl)))
  refine (div_le_div_of_nonneg_right ((measureReal_mono he).trans
    (envelope hc hp hz hl hh hs hr)) (by positivity : 0 ≤ r^4)).trans_eq ?_
  rw [Real.rpow_neg hr₀.le,Real.rpow_two]
  field_simp

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
