module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Spin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! An oriented isometry identifying two orthonormal frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Biarc Matrix WithLp
open scoped RealInnerProductSpace

variable {f g : Biarc.Frame}

theorem recover (f : Biarc.Frame) (x : Space) :
    f.point ⟪f.base,x⟫ ⟪f.tangent,x⟫ ⟪f.normal,x⟫ = x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    f.point_inner,real_inner_comm (f.point _ _ _) x]
  simp only [Biarc.Frame.point,inner_add_left,real_inner_smul_left]
  linarith only [f.coordinates x]

def send (f g : Biarc.Frame) (x : Space) :=
  g.point ⟪f.base,x⟫ ⟪f.tangent,x⟫ ⟪f.normal,x⟫

theorem project (f g : Biarc.Frame) (x : Space) :
    ⟪g.base,send f g x⟫ = ⟪f.base,x⟫ ∧
    ⟪g.tangent,send f g x⟫ = ⟪f.tangent,x⟫ ∧
    ⟪g.normal,send f g x⟫ = ⟪f.normal,x⟫ := by
  simp only [send,Biarc.Frame.point,inner_add_right,real_inner_smul_right,g.bb,g.bt,g.bn,
    g.tb,g.tt,g.tn,g.nb,g.nt,g.nn,mul_zero,mul_one,add_zero,zero_add,and_self]

theorem retract (f g : Biarc.Frame) (x : Space) : send g f (send f g x) = x := by
  obtain ⟨h,k,l⟩ := project f g x
  change f.point _ _ _ = _
  rw [h,k,l,recover]

def transfer (f g : Biarc.Frame) : Space ≃ₗᵢ[ℝ] Space where
  toFun := send f g
  invFun := send g f
  left_inv := retract f g
  right_inv := retract g f
  map_add' x y := by
    simp only [send,Biarc.Frame.point,inner_add_right]
    module
  map_smul' c x := by
    simp only [send,Biarc.Frame.point,real_inner_smul_right,RingHom.id_apply]
    module
  norm_map' x := by
    change ‖send f g x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,send,g.point_inner]
    linarith only [f.coordinates x]

theorem crosses (x y z w : Space) :
    ⟪skew x y,skew z w⟫ = ⟪x,z⟫*⟪y,w⟫-⟪x,w⟫*⟪y,z⟫ := by
  simp only [dot,skew,cross_dot_cross]

theorem handed (hf : f.hand = 1) (x y : Space) :
    ⟪f.base,skew x y⟫ = ⟪f.tangent,x⟫*⟪f.normal,y⟫-⟪f.tangent,y⟫*⟪f.normal,x⟫ ∧
    ⟪f.tangent,skew x y⟫ = ⟪f.normal,x⟫*⟪f.base,y⟫-⟪f.normal,y⟫*⟪f.base,x⟫ ∧
    ⟪f.normal,skew x y⟫ = ⟪f.base,x⟫*⟪f.tangent,y⟫-⟪f.base,y⟫*⟪f.tangent,x⟫ := by
  have ht : f.tangent = skew f.normal f.base := by rw [Biarc.Frame.tangent,hf,one_smul]
  have hb : skew f.tangent f.normal = f.base := by
    rw [ht,skew_twice,f.nn,f.bn,one_smul,zero_smul,sub_zero]
  have hn : skew f.tangent f.base = -f.normal := by
    rw [ht,skew_twice,f.nb,f.bb,one_smul,zero_smul,zero_sub]
  refine ⟨by rw [← hb,crosses],by rw [ht,crosses],?_⟩
  have h := crosses f.tangent f.base x y
  rw [hn,inner_neg_left] at h
  linarith only [h]

theorem oriented (hf : f.hand = 1) (hg : g.hand = 1) (x y : Space) :
    transfer f g (skew x y) = skew (transfer f g x) (transfer f g y) := by
  change send f g (skew x y) = skew (send f g x) (send f g y)
  obtain ⟨hb,ht,hn⟩ := handed hf x y
  obtain ⟨kb,kt,kn⟩ := handed hg (send f g x) (send f g y)
  obtain ⟨h₁,h₂,h₃⟩ := project f g x
  obtain ⟨k₁,k₂,k₃⟩ := project f g y
  conv_rhs => rw [← recover g (skew _ _)]
  conv_lhs => unfold send
  rw [kb,kt,kn,h₁,h₂,h₃,k₁,k₂,k₃,hb,ht,hn]

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
