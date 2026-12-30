module

public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NoncommRing

/-! Commutator algebra from two commuting light directions. A
single horizontal direction suffices here. The skew spatial operator
will be obtained by multiplication by the imaginary unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

variable {R : Type*} [Ring R]

def bracket (a b : R) := a*b-b*a

theorem flip (a b : R) : bracket a b = -bracket b a := by
  unfold bracket
  noncomm_ring

private theorem jacobi (a b c : R) :
    bracket a (bracket b c) = bracket (bracket a b) c + bracket b (bracket a c) := by
  unfold bracket
  noncomm_ring

private theorem sub_left (a b c : R) :
    bracket (a-b) c = bracket a c - bracket b c := by unfold bracket; noncomm_ring

private theorem sub_right (a b c : R) :
    bracket a (b-c) = bracket a b - bracket a c := by unfold bracket; noncomm_ring

private theorem add_left (a b c : R) :
    bracket (a+b) c = bracket a c + bracket b c := by unfold bracket; noncomm_ring

private theorem add_right (a b c : R) :
    bracket a (b+c) = bracket a b + bracket a c := by unfold bracket; noncomm_ring

private theorem neg_left (a b : R) : bracket (-a) b = -bracket a b := by
  unfold bracket
  noncomm_ring

private theorem neg_right (a b : R) : bracket a (-b) = -bracket a b := by
  unfold bracket
  noncomm_ring

private theorem self (a : R) : bracket a a = 0 := sub_self _

private theorem zero_left (a : R) : bracket 0 a = 0 := by simp [bracket]

private theorem zero_right (a : R) : bracket a 0 = 0 := by simp [bracket]

structure Relations (D G B M F : R) : Prop where
  gd : bracket G D = B
  gb : bracket G B = D
  db : bracket D B = -G
  gm : bracket G M = F
  gf : bracket G F = M
  md : bracket M D = 0
  mf : bracket M F = -G
  bf : bracket B F = 0

namespace Relations

variable {D G B M F : R} (h : Relations D G B M F)
include h

theorem direction : bracket M B = bracket D F := by
  conv_lhs => rw [← h.gd, jacobi, flip M G, h.gm, neg_left, flip F D, h.md, zero_right]
  rw [neg_neg,add_zero]

theorem g_dir : bracket G (bracket M B) = 0 := by
  rw [jacobi,h.gm,h.gb,h.md,flip F B,h.bf,neg_zero,add_zero]

theorem d_dir : bracket D (bracket M B) = F := by
  rw [jacobi,flip D M,h.md,neg_zero,zero_left,h.db,neg_right,flip M G,h.gm,neg_neg,zero_add]

theorem b_dir : bracket B (bracket M B) = M := by
  rw [h.direction,jacobi,flip B D,h.db,neg_neg,h.gf,h.bf,zero_right,add_zero]

theorem m_dir : bracket M (bracket M B) = B := by
  rw [h.direction,jacobi,h.md,zero_left,h.mf,neg_right,flip D G,h.gd,neg_neg,zero_add]

theorem f_dir : bracket F (bracket M B) = D := by
  rw [jacobi,flip F M,h.mf,neg_neg,h.gb,flip F B,h.bf,neg_zero,zero_right,add_zero]

theorem vertical : bracket (B+G) (B-G) = D+D := by
  rw [add_left,sub_right,sub_right,self,self,flip B G,h.gb]
  noncomm_ring

theorem rises : bracket D (F + bracket M B) = F + bracket M B := by
  rw [add_right,h.d_dir,← h.direction,add_comm]

theorem descends : bracket D (F - bracket M B) = -(F - bracket M B) := by
  rw [sub_right,h.d_dir,← h.direction,neg_sub]

theorem commute : bracket (B-G) (F + bracket M B) = 0 := by
  rw [sub_left,add_right,add_right,h.bf,h.b_dir,h.gf,h.g_dir,zero_add,add_zero,sub_self]

theorem transverse : bracket (B+G) (F + bracket M B) = M+M := by
  rw [add_left,add_right,add_right,h.bf,h.b_dir,h.gf,h.g_dir,zero_add,add_zero]

theorem transpose : bracket (F - bracket M B) (B-G) = M+M := by
  rw [sub_left,sub_right,sub_right,flip F B,h.bf,flip F G,h.gf,
    flip _ B,h.b_dir,flip _ G,h.g_dir]
  noncomm_ring

theorem horizontal : bracket (F - bracket M B) (F + bracket M B) = D+D := by
  rw [sub_left,add_right,add_right,self,self,h.f_dir,flip _ F,h.f_dir]
  noncomm_ring

theorem evolution_up :
    bracket (B+G-D) (F + bracket M B) = M+M-(F + bracket M B) := by
  rw [sub_left,h.transverse,h.rises]

theorem evolution_down :
    bracket (B+G-D) (F - bracket M B) = F - bracket M B := by
  rw [sub_left,h.descends,add_left,sub_right,sub_right,h.bf,h.b_dir,h.gf,h.g_dir]
  noncomm_ring

theorem evolution_turn : bracket (B+G-D) M = F - bracket M B := by
  rw [sub_left,add_left,h.gm,flip B M,flip D M,h.md]
  noncomm_ring

end Relations

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
