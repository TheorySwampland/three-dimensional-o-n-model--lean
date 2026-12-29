module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Support
import Mathlib.Tactic.Linarith

/-! Transverse translations preserve self-adjointness and act strongly continuously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Transverse

open Set Filter
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Ground H} {A B : H →L[ℂ] H} {C D : Set Point}

variable (T : Translation H)

theorem neg_star (a : Point) : star (T.op a) = T.op (-a) := by
  have hi := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.op a)).mp
    ((T.iso a).norm_map_of_map_zero (map_zero _))
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← hi y (T.op (-a) x)]
  change _ = inner ℂ (T.op a y) ((T.op a * T.op (-a)) x)
  rw [T.mul_neg]
  rfl

theorem star_act (a : Point) (h : star A = A) : star (T.act a A) = T.act a A := by
  simp only [Translation.act,star_mul,neg_star,neg_neg,h,mul_assoc]

omit [CompleteSpace H] in
theorem continuous_act (A : H →L[ℂ] H) (x : H) :
    Continuous (fun a => T.act a A x) := by
  rw [continuous_iff_continuousAt]
  intro a
  have h : Tendsto (fun b => b - a) (𝓝 a) (𝓝 0) := by
    have hh : Tendsto (fun b : Point => b - a) (𝓝 a) (𝓝 (a-a)) :=
      (continuous_id.sub continuous_const).tendsto a
    rwa [sub_self] at hh
  simpa only [ContinuousAt,Translation.act_add,sub_add_cancel] using
    T.tendsto_act h (T.act a A) x

theorem star_move (m : Motion H) (h : star A = A) :
    star (m.conjStarAlgEquiv A) = m.conjStarAlgEquiv A := by
  rw [← map_star,h]

theorem real_inner (ha : star A = A) (hb : star B = B) (h : A*B = B*A) (x : H) :
    (inner ℂ (A x) (B x)).im = 0 := by
  have he : inner ℂ (A x) (B x) = inner ℂ (B x) (A x) := by
    rw [← A.adjoint_inner_right,← B.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.star_eq_adjoint,ha,hb]
    exact congrArg (fun C : H →L[ℂ] H => inner ℂ x (C x)) h
  have him := congrArg Complex.im he
  rw [← inner_conj_symm (B x) (A x),Complex.conj_im] at him
  linarith

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
