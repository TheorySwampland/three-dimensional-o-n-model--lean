module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict inclusion for the two clipped regions in the unscaled table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

def localDisk (a θ r u : ℝ) := {z : ℂ | orbit (θ,r) • z ∈ cap a r u}

private theorem left_local (ht : θ ∈ belt) (hr : r ∈ widths) :
    V left a (θ,r) = localDisk a θ r (r-delta) := by
  ext z
  exact placed ht hr

private theorem top_local (ht : θ ∈ belt) (hr : r ∈ widths) :
    V top a (θ,r) = localDisk a θ r (r+delta) ∪
      (localDisk a θ r (r-delta) ∩ {z | orbit (θ,r) • z ∈ rim a r}) := by
  ext z
  exact placed ht hr

theorem closed_local (d : Plane a r u) (ht : θ ∈ belt) :
    closure (localDisk a θ r u) ⊆ closedBall 0 (281/1000) := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact (contained d ht hz).le

theorem left_motion (ha : Small a) (ht : θ ∈ belt) :
    Slice.Moving widths (fun r => V left a (θ,r)) := by
  constructor
  · intro r hr
    rw [left_local ht hr]
    exact (cap_open a r _).preimage (continuous_const_smul (orbit (θ,r)))
  · intro r hr
    rw [left_local ht hr]
    exact subset_closure.trans ((closed_local (lowerPlane ha hr) ht).trans
      (closedBall_subset_ball (by norm_num)))
  intro r hr s hs he
  rw [left_local ht hr,left_local ht hs]
  exact spread (lowerPlane ha hr) (lowerPlane ha hs) (by ring) he ht

theorem top_motion (ha : Small a) (ht : θ ∈ belt) :
    Slice.Moving widths (fun r => V top a (θ,r)) := by
  constructor
  · intro r hr
    rw [top_local ht hr]
    have h : Continuous (fun z : ℂ => orbit (θ,r) • z) := continuous_const_smul (orbit (θ,r))
    exact ((cap_open a r _).preimage h).union
      (((cap_open a r _).preimage h).inter ((rim_open a r).preimage h))
  · intro r hr
    rw [top_local ht hr]
    refine union_subset (subset_closure.trans ((closed_local (upperPlane ha hr) ht).trans
      (closedBall_subset_ball (by norm_num)))) ?_
    exact inter_subset_left.trans (subset_closure.trans
      ((closed_local (lowerPlane ha hr) ht).trans (closedBall_subset_ball (by norm_num))))
  intro r hr s hs he
  rw [top_local ht hr,top_local ht hs,closure_union]
  rintro z (hz|hz)
  · exact .inl (spread (upperPlane ha hr) (upperPlane ha hs) (by ring) he ht hz)
  have hz' := closure_mono inter_subset_left hz
  have hv := closed_local (lowerPlane ha hr) ht hz'
  rw [mem_closedBall,dist_zero_right] at hv
  refine .inr ⟨spread (lowerPlane ha hr) (lowerPlane ha hs) (by ring) he ht hz',
    rim_move ha ht hr hs he hv ?_⟩
  have h : Continuous (fun z : ℂ => stereo (orbit (θ,r) • z)) :=
    stereo_continuous.comp (continuous_const_smul (orbit (θ,r)))
  have hc : Continuous (fun z : ℂ => inward r (stereo (orbit (θ,r) • z))) := by
    unfold inward
    fun_prop
  exact closure_minimal (s := localDisk a θ r (r-delta) ∩ {z : ℂ | orbit (θ,r) • z ∈ rim a r})
    (t := {z : ℂ | -(a^11) ≤ inward r (stereo (orbit (θ,r) • z))})
    (fun x h => le_of_lt (show -(a^11) < inward r (stereo (orbit (θ,r) • x)) from h.2)) (isClosed_le continuous_const hc) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
