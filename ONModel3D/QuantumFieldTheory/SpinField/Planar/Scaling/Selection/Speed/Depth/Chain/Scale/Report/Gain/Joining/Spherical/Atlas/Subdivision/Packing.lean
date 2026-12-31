module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Center
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Scale the parent neighborhood into a fixed compact metric
ball. A single finite cover then counts possible parent centers
at every resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Filter Finset Real
open scoped Topology Classical

variable {n b : ℕ}

open Metric

def patch (n : ℕ) (z : Space) (r : ℝ) : Finset (Cell n) :=
  univ.filter fun u => dist u.center z ≤ r

theorem packing (A : ℝ) :
    ∃ M : ℕ, ∀ n > 0, ∀ z : Space, (patch n z (A/n)).card ≤ M := by
  have hr : (0:ℝ) < 1/32 := by norm_num
  obtain ⟨B,_,hB,hcover⟩ := (isCompact_closedBall (0 : Space) A).finite_cover_balls hr
  refine ⟨hB.toFinset.card,fun n hn z => ?_⟩
  let S := patch n z (A/n)
  let f (u : Cell n) := (n:ℝ) • (u.center-z)
  have near (u : Cell n) (hu : u ∈ S) :
      ∃ v ∈ hB.toFinset, dist (f u) v < 1/32 := by
    have he : f u ∈ closedBall (0 : Space) A := by
      rw [mem_closedBall,dist_zero_right]
      unfold f
      rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),← dist_eq_norm,mul_comm]
      exact (le_div_iff₀ (by positivity)).mp (mem_filter.mp hu).2
    obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp (hcover he)
    exact ⟨v,hB.mem_toFinset.mpr hv,mem_ball.mp h⟩
  choose v hv hd using near
  refine card_le_card_of_injOn (fun u => if h : u ∈ S then v u h else 0)
    (fun u hu => by change u ∈ S at hu; dsimp only; rw [dite_eq_left hu]; exact hv u hu) ?_
  intro u hu w hw he
  change u ∈ S at hu
  change w ∈ S at hw
  dsimp only at he
  rw [dite_eq_left hu,dite_eq_left hw] at he
  by_contra h
  have hi : 1/16 ≤ dist (f u) (f w) := by
    unfold f
    rw [dist_smul₀,Real.norm_of_nonneg (Nat.cast_nonneg _),dist_sub_right]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Cell.separate u w h) (Nat.cast_nonneg _))
    rw [gap]
    field_simp
    norm_num
  have ht := dist_triangle (f u) (v w hw) (f w)
  rw [dist_comm (v w hw) (f w)] at ht
  have hu' := hd u hu
  rw [he] at hu'
  linarith only [hi,ht,hu',hd w hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
