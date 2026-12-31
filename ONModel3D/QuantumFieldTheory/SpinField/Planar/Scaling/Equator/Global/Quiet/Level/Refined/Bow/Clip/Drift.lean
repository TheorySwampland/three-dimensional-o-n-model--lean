module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Inside
import Mathlib.Tactic.Linarith

/-! Compare membership at different chart scales by keeping
the physical point fixed. The displacement of a point in the unit
disk is at most six times the radial change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Metric Real
open Latitude (belt widths)
open Bow.Fan (zoom zoom_change)
open Terminal (view)
open scoped Pointwise

variable {θ r s : ℝ} {S : Set ℂ} {x : ℂ}

def adjustment (θ r s : ℝ) := Level.orbit (θ,r)/Level.orbit (θ,s)

theorem shift (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (he : r < s) :
    adjustment θ r s ∈ Icc (0:ℝ) 1 ∧ 1-adjustment θ r s ≤ 6*(s-r) := by
  have hs' := zoom ht hs
  have hp : 0 < Level.orbit (θ,s) := by linarith only [hs'.1]
  have hv := zoom_change ht hr hs he
  have hu : Level.orbit (θ,r) ≤ Level.orbit (θ,s) := by linarith only [hv.1,he]
  unfold adjustment
  refine ⟨⟨div_nonneg (by linarith only [(zoom ht hr).1]) hp.le,(div_le_one hp).mpr hu⟩,?_⟩
  rw [show 1-Level.orbit (θ,r)/Level.orbit (θ,s) =
      (Level.orbit (θ,s)-Level.orbit (θ,r))/Level.orbit (θ,s) by
      rw [sub_div,div_self hp.ne']]
  exact (div_le_self (sub_nonneg.mpr hu) hs'.1).trans hv.2

theorem drift (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths)
    (he : r < s) (hx : ‖x‖ < 1) :
    dist x (adjustment θ r s • x) ≤ 6*(s-r) := by
  obtain ⟨ha,hb⟩ := shift ht hr hs he
  rw [dist_eq_norm,show x-adjustment θ r s • x = (1-adjustment θ r s) • x by
    rw [sub_smul,one_smul],norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr ha.2) hx.le).trans hb

theorem scaled (ht : θ ∈ belt) (hs : s ∈ widths)
    (hx : adjustment θ r s • x ∈ S) :
    Level.orbit (θ,r) • x ∈ view θ s S := by
  have hp := orbit_pos (z := (θ,s)) ⟨ht,hs⟩
  refine ⟨_,hx,?_⟩
  dsimp only
  rw [adjustment,smul_smul,← mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']

theorem from_view (ht : θ ∈ belt) (hr : r ∈ widths) :
    Level.orbit (θ,r) • x ∈ view θ r S ↔ x ∈ S := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hp := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
    exact (smul_right_injective ℂ hp.ne' he : y = x) ▸ hy
  exact fun hx => ⟨_,hx,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
