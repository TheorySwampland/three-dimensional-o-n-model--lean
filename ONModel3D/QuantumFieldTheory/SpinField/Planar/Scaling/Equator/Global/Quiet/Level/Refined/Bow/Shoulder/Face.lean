module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Barrier
import Mathlib.Tactic.Linarith

/-! Convert a quadratic comparison of the defining functions
to a simultaneous signed membership test for both regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Set Real Metric Biarc
open Latitude (widths)
open Bow.Fan (Chart)
open Bow.Contact (constant)
open Terminal (face)

variable {θ d u β w l b r : ℝ} {g : Chart} {X Y Z : ℝ → Set ℂ}
    {p : ℝ → ℂ} {x : ℂ}

theorem scalar {v a s : ℝ} (hw : 0 < w) (ha : a ∈ Ioc (0:ℝ) 100)
    (he : |v-a*s| ≤ 10*(constant*w)^2) :
    (constant^4*w^2 < v → threshold w < s) ∧
    (v < -(constant^4*w^2) → s < -threshold w) := by
  have hp := threshold_pos hw
  have hi : 100*threshold w + 10*(constant*w)^2 ≤ constant^4*w^2 := by
    unfold threshold constant
    linarith only [sq_nonneg w]
  constructor
  · intro h
    by_contra! hn
    have hh := (mul_le_mul_of_nonneg_left hn ha.1.le).trans
      (mul_le_mul_of_nonneg_right ha.2 hp.le)
    linarith only [hh,hi,h,(abs_le.mp he).2]
  intro h
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left hn ha.1.le
  have ht := mul_le_mul_of_nonneg_right ha.2 hp.le
  linarith only [hh,ht,hi,h,(abs_le.mp he).1]

def Between (X Y Z : ℝ → Set ℂ) :=
  ∀ r ∈ widths, X r ∩ Y r ⊆ Z r ∧ Z r ⊆ X r ∪ Y r

theorem Pin.central (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths)
    (hz : Between X Y Z) (e : Bool) {v : ℝ}
    (hx : ‖scaled θ r x-scaled θ r (p r)‖ ≤ constant*w)
    (he : |v-Terminal.sign e ((Tip.altitude d b (scaled θ r x)-cos r)/sin r)| ≤
      10*(constant*w)^2) :
    (constant^4*w^2 < v → x ∈ face e (Z r) (Z r) ∩ face e (g.disk r) (g.disk r)) ∧
    (v < -(constant^4*w^2) → x ∉ face e (Z r) (Z r) ∪ face e (g.disk r) (g.disk r)) := by
  have hd := h.local_dist hr hx
  have hi (hk : threshold w < Fan.score θ d r x b) : x ∈ Z r ∩ g.disk r :=
    ⟨(hz r hr).1 (h.inner hr hd hk).1,(h.inner hr hd hk).2⟩
  have ho (hk : Fan.score θ d r x b < -threshold w) : x ∉ Z r ∪ g.disk r :=
    fun hm => h.outer hr hd hk (hm.imp_left (fun hi => (hz r hr).2 hi))
  rw [altitude_eq (h.panel.scene.view hr)] at he
  have hu := multiply (h.panel.scene.view hr) x
  cases e
  · simp only [Terminal.sign,Bool.false_eq_true,ite_false,← mul_neg] at he
    obtain ⟨ha,hb⟩ := scalar h.panel.pos hu he
    exact ⟨fun hn => ⟨fun hx => ho (show Fan.score θ d r x b < -threshold w by linarith only [ha hn]) (.inl hx),
      fun hx => ho (show Fan.score θ d r x b < -threshold w by linarith only [ha hn]) (.inr hx)⟩,
      fun hn he => he.elim (fun hx => hx (hi (neg_lt_neg_iff.mp (hb hn))).1)
        (fun hx => hx (hi (neg_lt_neg_iff.mp (hb hn))).2)⟩
  simp only [Terminal.sign,ite_true] at he
  obtain ⟨ha,hb⟩ := scalar h.panel.pos hu he
  exact ⟨fun hn => hi (ha hn),fun hn => ho (hb hn)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
