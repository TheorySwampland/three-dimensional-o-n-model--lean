module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For scales above the mesh, the new area lies in a thin shell at each registered site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Atlas (Space area)
open Spherical.Atlas.Gap (cover total mass density)
open Spherical.Mixed (Graph)
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric
open scoped Classical

variable {s t L D d : ℝ} {z : Space}

namespace Cloud

variable {I : Type} [Fintype I] {p : I → Space} {c u : Cloud}


theorem shell_nonneg (hL : 0 ≤ L) : 0 ≤ shell L := by
  have hu := unitVolume_pos
  unfold shell
  positivity

theorem upper {z : Space} (hz : ‖z‖ = 1) (hL : 0 ≤ L) (hs : 0 < s)
    (ht : s ≤ t) (hd : (1+L)*t ≤ 1) :
    area.real (ball z (t+L*s) \ ball z t) ≤ shell L*s*t^2 := by
  have ht' := hs.trans_le ht
  have h : t+L*s ≤ (1+L)*t := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hL)
  have hu := unitVolume_pos
  refine (Atlas.shell_area hz ht' (le_add_of_nonneg_right (by positivity))
    (h.trans hd)).trans ?_
  rw [add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity : 0 ≤ 48*unitVolume*(L*s))).trans_eq ?_
  unfold shell
  ring

omit [Fintype I] in
theorem added (h : ∀ i, c.Contains (p i) s)
    (hu : ∀ j, ∃ i, dist (u.point j) (p i) ≤ L*s) (ht : s ≤ t) :
    cover (c.add u).point (c.add u).height t ⊆ cover c.point c.height t ∪
      ⋃ i, ball (p i) (t+L*s) \ ball (p i) t := by
  rw [covered]
  rintro x (hx|hx)
  · exact Or.inl hx
  obtain ⟨j,_,hx⟩ := mem_iUnion.mp hx
  obtain ⟨i,hi⟩ := hu j
  by_cases hh : x ∈ ball (p i) t
  · obtain ⟨k,hk,he⟩ := h i
    exact Or.inl (mem_iUnion.mpr ⟨k,he.trans ht,by rw [hk]; exact hh⟩)
  refine Or.inr (mem_iUnion.mpr ⟨i,mem_ball.mpr ?_,hh⟩)
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hx) hi)

theorem shell_bound (h : ∀ i, c.Contains (p i) s) (hp : ∀ i, ‖p i‖ = 1)
    (hu : ∀ j, ∃ i, dist (u.point j) (p i) ≤ L*s)
    (hL : 0 ≤ L) (hs : 0 < s) (ht : s ≤ t) (hd : (1+L)*t ≤ 1) :
    mass (c.add u).point (c.add u).height t ≤ mass c.point c.height t +
      Fintype.card I * (shell L*s*t^2) := by
  refine (measureReal_mono (added h hu ht)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => upper (hp i) hL hs ht hd)).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]))

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
