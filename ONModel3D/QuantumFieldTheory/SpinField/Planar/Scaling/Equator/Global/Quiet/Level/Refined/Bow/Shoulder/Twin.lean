module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Finish
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The two cap frames give the outside shoulder. The sign
chooses unions or intersections without changing the contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Set Metric Real Biarc
open Tip (bend altitude)
open Terminal (face)
open Latitude (widths)
open Bow.Fan (Chart)
open Bow.Contact (constant)

def test (e : Bool) (d b r : ℝ) (y : Space) :=
  Terminal.sign e ((altitude d b y-cos r)/sin r)

variable {θ d b c r : ℝ} {x : ℂ}

theorem membership (h : Fan.Data θ d r) (e : Bool) (b : ℝ) (x : ℂ) :
    let A := cap (θ,r) d b
    (0 < test e d b r (scaled θ r x) → x ∈ face e A A) ∧
    (test e d b r (scaled θ r x) < 0 → x ∉ face e A A) := by
  have hp := Latitude.widths_sin h.radius
  dsimp only
  rw [test,scaled,height_eq]
  cases e
  · simp only [Terminal.sign,Bool.false_eq_true,ite_false,face,mem_compl_iff,not_not]
    change (0 < -_ → ¬cos r < _) ∧ (-_ < 0 → cos r < _)
    rw [neg_lt_zero,neg_pos,div_lt_iff₀ hp,zero_mul,
      div_pos_iff_of_pos_right hp,sub_neg,sub_pos]
    exact ⟨fun he => he.not_gt,id⟩
  simp only [Terminal.sign,ite_true,face]
  change (0 < _ → cos r < _) ∧ (_ < 0 → ¬cos r < _)
  rw [div_lt_iff₀ hp,zero_mul,div_pos_iff_of_pos_right hp,sub_neg,sub_pos]
  exact ⟨id,fun he => he.not_gt⟩

def Meets (e : Bool) (θ d b c l : ℝ) (p : ℝ → ℂ) (Z : ℝ → Set ℂ) :=
  ∀ r ∈ widths, ∀ x : ℂ, dist x (p r) ≤ 4*l →
    let A := cap (θ,r) d b
    let B := cap (θ,r) d c
    x ∈ face e (Z r) (Z r) ↔ x ∈ face e A A ∨ x ∈ face e B B

variable {u β w l : ℝ} {g : Chart} {X Y Z : ℝ → Set ℂ} {p : ℝ → ℂ}

theorem Pin.twins (h : Pin θ d u β w l g X Y p b)
    (k : Pin θ d u β w l g X Y p c) (hz : Between X Y Z) {e : Bool}
    (hm : Meets e θ d b c l p Z) :
    Fan.Shoulder constant θ w l p Z g.disk := by
  refine h.finish hz (s := 0) (t := 0) (e := e) (by norm_num) (by norm_num) ?_
  intro r hr
  have hl : l ≤ 1/100 := by linarith only [h.panel.visible,h.panel.scene.angle.2,pi_lt_four]
  have hw : w ≤ 1/1000000000000 := by linarith only [h.panel.tiny]
  have hd := h.panel.scene.view hr
  obtain ⟨f,j,hf,hj,h₁,h₂,h₃⟩ := frames hr e _ (stereo_unit _)
    (h.altitude hr) (k.altitude hr) (h.axes k hr) h.panel.pos hw
  refine ⟨f,j,?_⟩
  dsimp only
  rw [add_zero]
  refine ⟨hf,hj,?_,?_⟩
  · intro x hx
    have he := h₃ _ (stereo_unit _) (hx.le.trans hl)
    rw [h₁,h₂] at he
    have hu := hm r hr x ((near_chart hd.base hr (h.unit hr)
      (hx.le.trans (by linarith only [hl]))).trans (by linarith only [hx]))
    dsimp only at hu
    rw [hu]
    have hp := membership hd e b x
    have hq := membership hd e c x
    exact ⟨fun hi => (he.1 hi).imp hp.1 hq.1,fun hi hi' =>
      hi'.elim (hp.2 (he.2 hi).1) (hq.2 (he.2 hi).2)⟩
  intro y _ _
  rw [h₁,sub_self,abs_zero]
  positivity

theorem Pin.one (h : Pin θ d u β w l g X Y p b)
    (hz : Between X Y Z) (he : ∀ r ∈ widths, ∀ x : ℂ, dist x (p r) ≤ 4*l →
      (x ∈ Z r ↔ x ∈ cap (θ,r) d b)) :
    Fan.Shoulder constant θ w l p Z g.disk := by
  refine h.twins h hz (e := true) ?_
  intro r hr x hx
  simpa [face] using he r hr x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
