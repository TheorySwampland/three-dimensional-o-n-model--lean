module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Every sphere point has a nearby grid center on a facet at
which its largest coordinate is attained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical

open Finset
variable {n : ℕ} {p : Space}

theorem max_component (hp : ‖p‖ = 1) :
    ∃ i : Fin 4, 1/2 ≤ |p i| ∧ |p i| ≤ 1 ∧ ∀ j, |p j| ≤ |p i| := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |p j|) univ_nonempty
  have hb (j : Fin 4) : |p j| ≤ |p i| := hi j (mem_univ _)
  refine ⟨i,?_,(PiLp.norm_apply_le p i).trans_eq hp,hb⟩
  linarith only [hp,norm_le (abs_nonneg _) hb]

theorem cover (hn : 0 < n) (hp : ‖p‖ = 1) :
    ∃ u : Cell n, dist p u.center ≤ 4 * gap n := by
  obtain ⟨i,hi,hi',hh⟩ := max_component hp
  let a := |p i|⁻¹
  have hi₀ : 0 < |p i| := by linarith
  have ha : 1 ≤ a := one_le_inv₀ hi₀ |>.mpr hi'
  have hb (j : Fin 4) : |(a • p : Space) j| ≤ 1 := by
    change |a * p j| ≤ 1
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans ha),show a = |p i|⁻¹ from rfl,inv_mul_le_iff₀ hi₀,mul_one]
    exact hh j
  choose f hf using fun j => tick_near hn _ (hb (i.succAbove j))
  let u : Cell n := (i,decide (0 < p i),f)
  refine ⟨u,(radial_reduce hp u.center_norm ha u.lower).trans ?_⟩
  rw [u.restore,show (4:ℝ) = 2*2 by norm_num,mul_assoc]
  refine mul_le_mul_of_nonneg_left (dist_le (gap_pos hn).le fun j => ?_) zero_le_two
  rcases Fin.eq_self_or_eq_succAbove i j with h|⟨j,rfl⟩
  · subst j
    have he : (a • p : Space) u.1 = u.pivot u.1 := by
      rw [u.fixed]
      change |p i|⁻¹ * p i = if decide (0 < p i) then 1 else -1
      rcases lt_or_gt_of_ne (abs_pos.mp hi₀) with h|h
      · simp only [decide_eq_true_eq,ite_eq_right (not_lt_of_ge h.le),abs_of_neg h]
        rw [inv_neg,neg_mul,inv_mul_cancel₀ h.ne]
      · simp only [decide_eq_true_eq,ite_eq_left h,abs_of_pos h]
        field_simp
    change |(a • p : Space) u.1 - u.pivot u.1| ≤ _
    rw [he,sub_self,abs_zero]
    exact (gap_pos hn).le
  · rw [Cell.free]
    exact hf j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
