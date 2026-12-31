module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Estimate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The report experiment may have a large horizon, but its
velocity has compact support at the fixed physical separation.
Use the original window and a smaller box for summation by parts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation

open Critical Real Stress.Fixed
open Selection.Observation.Estimate
open Discrete.Cover (Layout Sizes horizon box_le wordRadius Plateau)
open Ward.Blur (wordField wordWindow)
open Selection.Speed (spacing)

variable {F : Frame} {m r M : ℕ} {w : Site} {h q L u B : ℝ}

theorem physical_norm (F : Frame) (z : Site) :
    (spacing F.t).val*‖z‖ = ‖F.position z‖ := by
  simp only [position_norm,spacing,exp_neg,div_eq_inv_mul]

theorem physical_coord (F : Frame) (z : Site) (j : Fin 3) :
    (spacing F.t).val*(z j : ℝ) = F.position z j := by
  simp only [position,Count.dilation,spacing,exp_neg,div_eq_inv_mul]

theorem pair_size (hw : ‖F.position w‖ ≤ B) (i : Fin 2) :
    (spacing F.t).val * ‖![0,w] i‖ ≤ B := by
  rw [physical_norm]
  fin_cases i
  · change ‖F.position 0‖ ≤ _
    rw [position_zero,norm_zero]
    exact (norm_nonneg _).trans hw
  exact hw

theorem pair_layout (s : Sizes (spacing F.t) q h m)
    (hw : 8*h < ‖F.position w‖) (hw' : ‖F.position w‖ < 3/q) :
    Layout m (wordRadius (spacing F.t) h) (horizon (spacing F.t) q) ![0,w] := by
  refine s.word (fun i => (pair_size le_rfl i).trans_lt hw') ?_
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change 8*h < _ * dist (0:Site) w
    rwa [dist_zero_left,physical_norm]
  · change 8*h < _ * dist w (0:Site)
    rwa [dist_zero_right,physical_norm]
  exact (hij rfl).elim

theorem compact_layout (s : Sizes (spacing F.t) q h m)
    (p : Layout m (wordRadius (spacing F.t) h) M ![0,w])
    (hw : ‖F.position w‖ ≤ L) (hL : 1 ≤ L) (ht : 0 ≤ F.t) :
    Layout m (wordRadius (spacing F.t) h) (F.extent L) ![0,w] := by
  have hc : 8*(L*exp F.t) ≤ F.extent L := Nat.le_ceil _
  have h₀ := one_le_mul_of_one_le_of_one_le hL (one_le_exp ht)
  refine ⟨p.positive,p.room,p.wide,?_,?_,p.apart⟩
  · have hg := s.word_bounds.2.trans (s.unit.trans hL)
    change exp (-F.t)*_ ≤ L at hg
    rw [exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _)] at hg
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hg,hc]
  intro i
  have hg := pair_size hw i
  change exp (-F.t)*_ ≤ L at hg
  rw [exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _)] at hg
  have hn : (F.extent L:ℝ) ≤ 4*(↑(F.extent L / 4:ℕ):ℝ) + 3 := by
    exact_mod_cast (show F.extent L ≤ 4*(F.extent L / 4)+3 by omega)
  rw [mem_box_norm]
  linarith only [hg,hc,hn,h₀]

theorem rigid_box (s : Sizes (spacing F.t) q h m)
    (p : Layout m (wordRadius (spacing F.t) h) M ![0,w])
    (hr : 3*r ≤ m) (hw : ‖F.position w‖ ≤ L) (hL : 1 ≤ L) (ht : 0 ≤ F.t) :
    Ward.Rigid (spacing F.t) (wordWindow (spacing F.t) m M p.pos (by decide : 0 < 2) h r)
      ![0,w] (box (F.extent L)) := by
  have pc := compact_layout s p hw hL ht
  have hh := Ward.Blur.word_rigid p s.cells (Ward.Blur.word_room s) (by decide : 0 < 2) hr
  exact ⟨fun i => box_le (Nat.div_le_self _ _) (pc.center i),
    fun y hy => Ward.Blur.word_far pc hr y (fun hz => hy (box_le (Nat.sub_le ..) hz)),
    hh.center,hh.flat⟩

theorem local_velocity (s : Sizes (spacing F.t) q h m)
    (p : Layout m (wordRadius (spacing F.t) h) M ![0,w])
    (hr : 3*r ≤ m) (hw : ‖F.position w‖ ≤ B) (hu : 4*u ≤ h) :
    LocalVelocity F (wordWindow (spacing F.t) m M p.pos (by decide : 0 < 2) h r) u w (24*B) := by
  let a := spacing F.t
  let H := wordRadius a h
  have ha := a.property
  have hi : (H:ℝ) ≤ 2*(↑(H/2+1:ℕ):ℝ) := by
    exact_mod_cast (show H ≤ 2*(H/2+1) by omega)
  have hb : u ≤ a.val * (↑(H/2+1:ℕ):ℝ) := by
    have h₀ : h/2 ≤ a.val * H := s.word_bounds.1
    linarith only [hu,h₀,mul_le_mul_of_nonneg_left hi ha.le]
  have hm (y : Site) (hy : ‖F.position y‖ ≤ u) : y ∈ box (H/2+1) := by
    rw [mem_box_norm]
    exact le_of_mul_le_mul_left (((physical_norm F y).le.trans hy).trans hb) ha
  have hv := Ward.Blur.word_plateau p hr
  refine ⟨fun j y hy => ?_,fun j y hy => ?_,fun j y => ?_,?_⟩
  · have he := hv 0 j y (by rw [Matrix.cons_val_zero,sub_zero]; exact hm y hy)
    rw [Matrix.cons_val_zero,Pi.zero_apply,Int.cast_zero,mul_zero] at he
    exact he
  · exact (hv 1 j y (hm _ hy)).trans (physical_coord F w j)
  · exact (word_bound (spacing F.t) h hr (pair_size hw) j y).trans_eq (by norm_num)
  linarith only [hw,norm_nonneg (F.position w)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation
