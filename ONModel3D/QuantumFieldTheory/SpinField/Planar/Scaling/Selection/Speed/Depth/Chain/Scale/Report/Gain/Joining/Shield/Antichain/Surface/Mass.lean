module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Area
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Assign a covering ancestor at each active radius and sum just one spherical density bound for each name. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Filter MeasureTheory Set Metric
open scoped Classical
variable {ι σ : Type} [Fintype ι] [Fintype σ]
    {p : ι → Space} {a : ι → ℝ} {q : σ → Space} {s : σ → ℝ}
    {c C R D r : ℝ} {z : Space}
set_option maxHeartbeats 900000

def Covers (p : ι → Space) (a : ι → ℝ) (q : σ → Space) (s : σ → ℝ) (c C D : ℝ) :=
  ∀ i, ∀ r ∈ Ioc 0 D, a i ≤ r →
    ∃ j, c*s j ≤ r ∧ r ≤ C*s j ∧ dist (p i) (q j) ≤ C*s j

omit [Fintype ι] [Fintype σ] in
theorem Covers.inclusion (h : Covers p a q s c C D) (hr : r ∈ Ioc 0 D) :
    cover p a r ⊆ ⋃ j, patch c C (s j) (q j) r := by
  intro y hy
  obtain ⟨i,ha,hi⟩ := mem_iUnion.mp hy
  obtain ⟨j,hj,hR,he⟩ := h i r hr ha
  refine mem_iUnion.mpr ⟨j,?_⟩
  rw [patch,ite_eq_left (And.intro hj hR),mem_ball]
  linarith only [mem_ball.mp hi,hR,he,dist_triangle y (p i) (q j)]

omit [Fintype ι] in
theorem Covers.density_le (h : Covers p a q s c C D) (hc : 0 < c) (hC : 0 < C)
    (hq : ∀ j, ‖q j‖ = 1) (hs : ∀ j, 0 < s j) (hr : r ∈ Ioc 0 D) :
    density p a r ≤ ∑ j, weight c C (s j) r := by
  have hm := (measureReal_mono (μ := area) (h.inclusion hr)).trans
    (measureReal_iUnion_fintype_le _)
  refine (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ r^4)).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => density_patch (hq j) hc hC (hs j) hr.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
