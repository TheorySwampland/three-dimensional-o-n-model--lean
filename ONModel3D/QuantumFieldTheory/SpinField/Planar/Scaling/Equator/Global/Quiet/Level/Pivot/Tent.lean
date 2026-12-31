module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Station
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Close a short patch between two tangent arcs by small, fixed
tilts of a third support. The clipping supports have negative bend,
so the patch returns to the floor on both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Metric Biarc
open scoped RealInnerProductSpace

namespace Tent

def outer : ℝ := 1/10^30
def arm : ℝ := outer/1000
def angle : ℝ := 1/10^20
def width (L : ℝ) := 10^25*L^2
def turn (L : ℝ) := 10^31*L
def chip (L : ℝ) := L/10^6
def tip (L : ℝ) := (chip L)^3

def left (f : Frame) (x L : ℝ) :=
  Support.tilted f (-20) (-(1/10^25)) ((10*L-x)/10^25)
def right (f : Frame) (x L : ℝ) :=
  Support.tilted f (-20) (1/10^25) ((x-L/10^5)/10^25)
def patch (f : Frame) (α β x L : ℝ) : Patch :=
  ⟨Support.based f β,Support.based f α,left f x L,right f x L⟩

structure Data (f : Frame) (α β x L : ℝ) : Prop where
  length : L ∈ Ioc (0:ℝ) (1/10^80)
  start : |x| ≤ 10^8*L
  roof : |α| ≤ 11
  floor : |β| ≤ 11
  gap : β < α
  curved : α ≠ 0
  curved' : β ≠ 0
  pole : ‖f.base-north‖ ≤ 1/10^40
  up : ‖f.normal-triple 0 1 0‖ ≤ 1/100

variable {f k : Frame} {α β x L a b y e r : ℝ} {z : Space}

theorem left_score (f : Frame) (x L : ℝ) (z : Space) :
    (left f x L).score z = f.score (-20) z + (⟪f.tangent,z⟫-x+10*L)/10^25 := by
  simp only [left,Support.tilted,Support.score,Frame.score,inner_add_left,real_inner_smul_left]
  ring

theorem right_score (f : Frame) (x L : ℝ) (z : Space) :
    (right f x L).score z = f.score (-20) z + (x-L/10^5-⟪f.tangent,z⟫)/10^25 := by
  simp only [right,Support.tilted,Support.score,Frame.score,inner_add_left,real_inner_smul_left]
  ring

theorem score_order (f : Frame) (h : a ≤ b) (hz : ‖z‖ = 1) : f.score a z ≤ f.score b z := by
  rw [f.score_chord a hz,f.score_chord b hz]
  exact sub_le_sub (mul_le_mul_of_nonneg_right h (by positivity)) le_rfl

namespace Data

variable (h : Data f α β x L)
include h

theorem left_form : (left f x L).Form f L (-20) := by
  apply Support.tilted_form _ (by norm_num) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h.start).1,(abs_le.mp h.start).2,h.length.1]

theorem right_form : (right f x L).Form f L (-20) := by
  apply Support.tilted_form _ (by norm_num) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h.start).1,(abs_le.mp h.start).2,h.length.1]

theorem upright : (patch f α β x L).Upright := by
  have hi : L ≤ 1 := by linarith only [h.length.2]
  exact ⟨(Support.based_form f h.floor h.length.1.le).upright hi h.up,
    (Support.based_form f h.roof h.length.1.le).upright hi h.up,
    h.left_form.upright hi h.up,h.right_form.upright hi h.up⟩

theorem visible (hk : Choice f k a b y L e) (hr : r ∈ Icc L (1/10^22))
    (h₁ : (Support.based f α).radial k ≠ 0)
    (h₂ : (Support.based f β).radial k ≠ 0) : (patch f α β x L).Visible k r := by
  refine ⟨(Support.based_form f h.floor h.length.1.le).visible hk hr h₂,
    (Support.based_form f h.roof h.length.1.le).visible hk hr h₁,
    h.left_form.visible hk hr ?_,h.right_form.visible hk hr ?_⟩
  · linarith only [(abs_le.mp (h.left_form.radial_error hk)).2,h.length.2]
  linarith only [(abs_le.mp (h.right_form.radial_error hk)).2,h.length.2]

theorem first_visible (hk : Choice f k α β y L 1) :
    (patch f α β x L).Visible k L := by
  refine h.visible hk ⟨le_rfl,by linarith only [h.length.2]⟩ ?_ hk.radial
  rw [← hk.same]
  change α+⟪k.pole α,k.base⟫ ≠ 0
  rw [Frame.pole,inner_add_left,real_inner_smul_left,k.nb,k.bb]
  intro he
  exact h.curved (by linarith only [he])

theorem last_visible (hk : Choice f k β α y L (-1)) :
    (patch f α β x L).Visible k (4*outer) := by
  refine h.visible hk ⟨by unfold outer; linarith only [h.length.2],by norm_num [outer]⟩ hk.radial ?_
  rw [← hk.same]
  change β+⟪k.pole β,k.base⟫ ≠ 0
  rw [Frame.pole,inner_add_left,real_inner_smul_left,k.nb,k.bb]
  intro he
  exact h.curved' (by linarith only [he])

theorem order (hz : ‖z‖ = 1) :
    f.score (-20) z ≤ f.score β z ∧ f.score β z ≤ f.score α z :=
  ⟨score_order _ (by linarith only [(abs_le.mp h.floor).1]) hz,score_order _ h.gap.le hz⟩

theorem off (hz : ‖z‖ = 1)
    (ht : ⟪f.tangent,z⟫ ≤ x-10*L ∨ x-L/10^5 ≤ ⟪f.tangent,z⟫) :
    (patch f α β x L).agrees (Support.based f β) z := by
  have hh : (left f x L).score z ≤ f.score β z ∨ (right f x L).score z ≤ f.score β z := by
    rw [left_score,right_score]
    exact ht.imp (fun he => by linarith only [he,(h.order hz).1])
      (fun he => by linarith only [he,(h.order hz).1])
  constructor
  · refine ⟨?_,fun he => .inl he⟩
    rintro (he|he)
    · exact he
    exact hh.elim (fun hl => lt_of_lt_of_le he.2.1 hl) (fun hr => lt_of_lt_of_le he.2.2 hr)
  refine ⟨And.left,fun he => ⟨he,.inr ?_⟩⟩
  have hn : f.score β z < 0 := (Support.mem_reverse _).mp he
  exact hh.imp (fun hl => (Support.mem_reverse _).mpr (hl.trans_lt hn))
    (fun hr => (Support.mem_reverse _).mpr (hr.trans_lt hn))

theorem on_patch (hz : ‖z‖ = 1) (hd : ‖z-f.base‖ ≤ 10^9*L)
    (ht : ⟪f.tangent,z⟫ ∈ Icc (x-3*L) (x-L/50000)) :
    (patch f α β x L).agrees (Support.based f α) z := by
  have hh : f.score α z ≤ f.score (-20) z + L/10^30 := by
    rw [f.score_chord α hz,f.score_chord (-20) hz]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp h.roof).2 (sq_nonneg ‖z-f.base‖),
      pow_le_pow_left₀ (norm_nonneg _) hd 2,mul_le_mul_of_nonneg_right h.length.2 h.length.1.le,h.length.1]
  have hl : f.score α z ≤ (left f x L).score z := by
    rw [left_score]
    linarith only [hh,ht.1,h.length.1]
  have hr : f.score α z ≤ (right f x L).score z := by
    rw [right_score]
    linarith only [hh,ht.2]
  constructor
  · refine ⟨fun he => he.elim (fun hx => lt_of_lt_of_le hx (h.order hz).2) And.left,?_⟩
    exact fun he => .inr ⟨he,lt_of_lt_of_le he hl,lt_of_lt_of_le he hr⟩
  constructor
  · rintro ⟨_,he|he|he⟩
    · exact he
    · exact (Support.mem_reverse _).mpr (hl.trans_lt ((Support.mem_reverse _).mp he))
    exact (Support.mem_reverse _).mpr (hr.trans_lt ((Support.mem_reverse _).mp he))
  exact fun he => ⟨(Support.mem_reverse _).mpr
    ((h.order hz).2.trans_lt ((Support.mem_reverse _).mp he)),.inl he⟩

end Data
end Tent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
