module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Rotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Align two pairs of vectors with identical Gram matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Biarc Real
open scoped RealInnerProductSpace

structure Pair (p n : Space) (d w : ℝ) : Prop where
  unit : ⟪p,p⟫ = 1
  angle : ⟪n,p⟫ = d
  length : ⟪n,n⟫ = d^2+w^2
  pos : 0 < w

namespace Pair

variable {p n q m : Space} {d w : ℝ}

def frame (h : Pair p n d w) : Biarc.Frame where
  base := p
  normal := w⁻¹ • (n-d • p)
  hand := 1
  bb := h.unit
  nn := by
    have hw := h.pos
    simp only [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
      h.length,h.unit,h.angle,show ⟪p,n⟫ = d from (real_inner_comm ..).trans h.angle]
    field_simp
    ring
  bn := by
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,h.unit,
      real_inner_comm,h.angle,mul_one,sub_self,mul_zero]
  hh := one_pow _

theorem expand (h : Pair p n d w) : n = d • h.frame.base + w • h.frame.normal := by
  change n = d • p + w • (w⁻¹ • (n-d • p))
  rw [smul_inv_smul₀ h.pos.ne',add_sub_cancel]

def turn (h : Pair p n d w) (k : Pair q m d w) := transfer h.frame k.frame

theorem proper (h : Pair p n d w) (k : Pair q m d w) (x y : Space) :
    h.turn k (skew x y) = skew (h.turn k x) (h.turn k y) :=
  oriented rfl rfl x y

theorem marker (h : Pair p n d w) (k : Pair q m d w) : h.turn k p = q := by
  change send h.frame k.frame h.frame.base = k.frame.base
  rw [send,h.frame.bb,h.frame.tb,h.frame.nb,Biarc.Frame.point,one_smul,zero_smul,
    zero_smul,add_zero,add_zero]

theorem second (h : Pair p n d w) (k : Pair q m d w) : h.turn k n = m := by
  have hb : h.turn k h.frame.base = k.frame.base := h.marker k
  have hn : h.turn k h.frame.normal = k.frame.normal := by
    change send h.frame k.frame h.frame.normal = _
    rw [send,h.frame.bn,h.frame.tn,h.frame.nn,Biarc.Frame.point,zero_smul,zero_smul,
      one_smul,zero_add,zero_add]
  calc
    _ = h.turn k (d • h.frame.base + w • h.frame.normal) := congrArg _ h.expand
    _ = _ := by rw [map_add,map_smul,map_smul,hb,hn,← k.expand]

end Pair

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
