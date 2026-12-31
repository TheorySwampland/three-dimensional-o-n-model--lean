module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Shoulder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two changes each satisfy the physical containment, advance and diameter conditions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

open Terminal (view)
open Loop.Ratio (radius)

variable {F E : ℝ → ℝ → Set ℂ}

theorem returned (ht : θ ∈ belt) (hr : r ∈ widths) (F : ℝ → ℝ → Set ℂ) :
    view θ r (V F a (θ,r)) = F a r := by
  rw [view,V,smul_inv_smul₀ (orbit_pos (z := (θ,r)) ⟨ht,hr⟩).ne']

theorem within_hull (ha : Small a) (ht : θ ∈ belt) (hr : r ∈ widths) (hw : w ∈ wide a r)
    (he : orbit (θ,r) • z = w) : z ∈ Physical.hull (radius (θ,r)) := by
  have hp := (ratio_mem (z := (θ,r)) ⟨ht,hr⟩).1
  have hh : 0 < Physical.thickness (radius (θ,r)) :=
    one_div_pos.mpr (by linarith only [hp])
  rw [Physical.hull,mem_ball_zero_iff]
  have hd : ‖z‖ < 281/1000 := by
    rw [← he] at hw
    rcases hw with h|h
    · exact contained (lowerPlane ha hr) ht h
    exact contained (upperPlane ha hr) ht h
  linarith only [hd,hh]

structure Pair (a θ : ℝ) (F E : ℝ → ℝ → Set ℂ) : Prop where
  boundaries : ∀ r ∈ widths, Terminal.Rim 3 100 a (V F a (θ,r)) ∧
    Terminal.Rim 3 100 a (V E a (θ,r))
  inside : ∀ r ∈ widths, F a r ⊆ E a r ∧ E a r ⊆ wide a r
  change : ∀ r ∈ widths, E a r \ F a r ⊆ left a r \ right a r
  later : ∀ r ∈ widths, ∀ s ∈ widths, r+100*a^2 < s → E a r ⊆ F a s

theorem Pair.motion (p : Pair a θ F E) (ha : Small a) (ht : θ ∈ belt) :
    Terminal.Motion 3 100 θ a (fun r => V F a (θ,r)) (fun r => V E a (θ,r)) := by
  refine ⟨p.boundaries,?_,?_,?_⟩
  · intro r hr
    have hm := p.inside r hr
    constructor
    · exact fun _ hz => (placed ht hr).mpr (hm.1 ((placed ht hr).mp hz))
    exact fun _ hz => within_hull ha ht hr (hm.2 ((placed ht hr).mp hz)) rfl
  · intro r hr s hs he
    rw [returned ht hr,returned ht hs]
    exact p.later _ hr _ hs he
  refine ⟨anchor,fun r hr s hs => (anchor_motion hr hs).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)),?_⟩
  intro r hr
  rw [returned ht hr,returned ht hr]
  exact fun _ hz => close ha hr (p.change r hr hz)

theorem Pair.cut (p : Pair a θ F E) (ha : Small a) (ht : θ ∈ belt)
    (hd : |d| ≤ delta) (h : ∀ r ∈ widths, cap a r (r+d) \ F a r ⊆ left a r \ right a r ∧
      E a r \ cap a r (r+d) ⊆ left a r \ right a r)
    (l : ℝ) :
    Terminal.Cut 3 100 θ a l (fun r => V F a (θ,r)) (fun r => V E a (θ,r)) := by
  have hb : |d| ≤ 1/100 := hd.trans (by norm_num [delta])
  refine ⟨p.motion ha ht,d,d,true,hb,hb,?_⟩
  intro r hr
  rw [returned ht hr,returned ht hr]
  have hx : Plane a r (r+d) := ⟨ha,hr,by rw [add_sub_cancel_left]; exact hd⟩
  exact ⟨anchor r,hx.frame,hx.frame,fun _ hz => close ha hr (p.change r hr hz),
    hx.shoulder (h r hr).1 (h r hr).2 l⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
