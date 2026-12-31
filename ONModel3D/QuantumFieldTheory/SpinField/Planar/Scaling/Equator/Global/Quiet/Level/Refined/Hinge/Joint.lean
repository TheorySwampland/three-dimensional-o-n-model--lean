module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The clipped great-circle arms satisfy the shared shoulder and motion hypotheses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge

open Set Metric Real Filter
open Bow (Readout)
open Bow.Fan
open Latitude (belt widths)
open Congruence (Aim)
open scoped Topology

variable {θ d r s C : ℝ}

open Biarc
open Tip (altitude east)
open scoped RealInnerProductSpace Pointwise

variable {a b m t w l e : ℝ} {x y : Space}

theorem joint {β : ℝ} (ht : θ ∈ belt) (hd : d ∈ Icc (β/8) β)
    (hp : 0 < β) (hw : β ≤ w) (hc : 100*1000000000000*w ≤ l)
    (hl : l ≤ 1/10000000000) (he : w^3 ≤ 1/100000000 * β^2) :
    Joint 1000000000000 θ w l (circle θ)
      (fun r => Bow.arm (θ,r) d π) (fun r => Bow.arm (θ,r) d 0) := by
  have h : Regime d w l := ⟨lt_of_lt_of_le (by positivity) hd.1,hd.2.trans hw,hc,hl⟩
  have h₁ := (left_face ht h.pos).ends h ht
  have h₂ := (right_face ht h.pos).ends h ht
  have h₃ := (both_face ht h.step).ends h ht
  have h₄ := (either_face ht h.pos).ends h ht
  refine ⟨?_,?_,?_,?_,h₁,h₂,h₃,h₄⟩
  · intro r hr
    rw [(circle_wide ht).diameter r hr,circle_radius]
    linarith only [(base_range ht hr).1,hl]
  · intro r hr
    apply rims ⟨ht,h.step,hr⟩
    have ht' : β^2 ≤ β := by
      rw [sq]
      exact mul_le_of_le_one_right hp.le (hw.trans (h.control.trans (by norm_num)))
    linarith only [ht',hp,he,hd.1]
  · intro r hr
    rw [Chart.disk,circle_center,circle_radius,mem_ball_zero_iff,norm_zero]
    linarith only [(base_range ht hr).1]
  intro r hr s hs x hx hx'
  have hr₀ (t : ℝ) (ht' : t ∈ widths) : (circle θ).disk t = Bow.cap (θ,t) 0 0 := by
    rw [Chart.disk,circle_center,circle_radius,base_disk ht ht']
  rw [hr₀ r hr] at hx
  have hu := (sweep ht h.step h.small (le_refl 50000)).later r hr s hs x
    (Or.elim hx id (fun h => .inl (.inr h))) (by
      linarith only [hx',mul_nonneg h.width.le
        (reach_nonneg ((circle θ).start r) ((circle θ).finish r) x)])
  refine ⟨hu,?_⟩
  rw [hr₀ s hs]
  rwa [Bow.overlap (show (θ,s) ∈ Loop.patch from ⟨ht,hs⟩)
    (show d ∈ Icc 0 (1/100) from ⟨h.pos.le,h.step.2.trans (by norm_num)⟩)] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end
