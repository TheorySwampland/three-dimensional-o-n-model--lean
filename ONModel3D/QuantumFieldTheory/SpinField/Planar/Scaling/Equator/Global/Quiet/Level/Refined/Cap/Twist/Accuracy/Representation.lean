module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Criterion
import Mathlib.Tactic.Ring

/-! At a fixed mesh, the full-space quarter representative reads every bounded self-adjoint probe. Adding the small magnetic correction gives the exact limiting measurement on the same family of states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Filter Set
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x y z a : H} {U : Motion H}
    {F G : H → ℝ} {C P : ℝ} {K : Submodule ℂ H} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {m : ℕ} {Y : ℕ → Row.self B}

theorem finite (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hΩ : ‖Ω‖ = 1) (h : Fast.Test B Ω F P m) (hp : 0 ≤ P) :
    ∃ z Y, ‖z‖ ≤ 162*P*Projection.budget m ∧ Signal.Represents u v K F z Y ∧
      ∀ A : Row.self B.commutant, (Local.response F Ω (A.val Ω) : ℂ) =
        ⟪z,Row.opposite u v A⟫_ℂ := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  obtain ⟨z,hz,hr,he⟩ := Row.vector u v h.affine hΩ h.bound hp
  obtain ⟨w,Z,hw,ht,hh⟩ := Match.projection u v z
  refine ⟨w,Z,hw.trans hz,⟨ht,fun x a ha hx _ => ?_⟩,fun A => ?_⟩
  · obtain ⟨V,_,_,_,hv,hu⟩ := Match.sequence ha hΩ hx
    have hf := h.stable _ hx (fun n => (hv n).1.unit) (fun n => (hv n).2.1) hu
    have hg := Match.weak ha (fun n => (hv n).1.remote) hu (fun n => (hv n).2.2) ht
    rw [reality ht ha hΩ hx,real_inner_eq_re_inner ℂ]
    refine congrArg Complex.ofReal (tendsto_nhds_unique_of_eventuallyEq hf
      ((Complex.continuous_re.tendsto _).comp hg) (.of_forall fun n => ?_)).symm
    have hl := hh ⟨_,mul_mem (star_mem (hv n).1.remote) (hv n).1.remote,by simp⟩
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ] at hl
    exact (he _ (hv n).1.remote).trans hl
  rw [Image.real u v ht A,← hh A,real_inner_eq_re_inner ℂ]
  exact congrArg Complex.ofReal (hr _ A.property.1 A.property.2)

theorem compensated (hΩ : ‖Ω‖ = 1) (h : Fast.Test B Ω F P m) (hp : 0 ≤ P)
    (he : Signal.Estimate u v U K (fun x => G x - F x) C) (hc : 0 ≤ C) :
    ∃ z y Y, ‖z‖ ≤ 162*P*Projection.budget m ∧ ‖y‖ ≤ C*‖Scalar.center Ω U‖ ∧
      Signal.Represents u v K G (z+y) Y ∧
      ∀ A : Row.self B.commutant, (Local.response F Ω (A.val Ω) : ℂ) =
        ⟪z,Row.opposite u v A⟫_ℂ := by
  obtain ⟨z,Z,hz,hs,hr⟩ := finite (K := K) u v hΩ h hp
  obtain ⟨y,Y,hy,ht⟩ := correction (u := u) (v := v) (K := K) (U := U)
    (F := fun x => G x - F x) he hc hΩ
  refine ⟨z,y,fun n => Z n + Y n,hz,hy,⟨?_,?_⟩,hr⟩
  · exact (hs.converges.add ht.converges).congr fun n => (map_add _ _ _).symm
  intro x a hx hu ha
  rw [inner_add_left,hs.reads x a hx hu ha,ht.reads x a hx hu ha,Complex.ofReal_sub]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
