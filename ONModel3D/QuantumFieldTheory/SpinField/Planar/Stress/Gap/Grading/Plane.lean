module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Conjugation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Injective
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Adjoint
import Mathlib.Tactic.Module

/-!
# From the plane reflection to a radial positive form

A plane at height minus one half suffices. The map exp K₂ conjugates
translations to the plane adjoints of Kᵢ. Pulling the form back through
this map gives the radial adjoints on the algebraic insertion space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}

theorem Law.normal_bracket (h : A.Law) :
    Shift.Bracket (A.K 2) (A.P 2) ((2 : ℝ) • A.D) (A.K 2) := by
  constructor
  · intro x
    simp [h.kp]
  · intro x
    rw [LinearMap.smul_apply,map_smul,LinearMap.smul_apply,h.dk]
    module
  · exact fun x => rfl

theorem Law.tangent_bracket (h : A.Law) {i : Fin 3} (hi : i ≠ 2) :
    Shift.Bracket (A.K 2) (A.P i) ((-2 : ℝ) • A.M 2 i) (-A.K i) := by
  constructor
  · intro x
    rw [h.kp,ite_eq_right (Ne.symm hi),LinearMap.smul_apply]
    module
  · intro x
    rw [LinearMap.smul_apply,map_smul,LinearMap.smul_apply,LinearMap.neg_apply,
      h.rotateK,ite_eq_right hi,ite_eq_left rfl]
    module
  · intro x
    rw [LinearMap.neg_apply,map_neg,h.kk,LinearMap.neg_apply]

theorem Law.lower_commutes (h : A.Law) (hn : Shift.Nil (A.K 2)) (i : Fin 3) (x : W) :
    Shift.exp hn (A.K i x) = A.K i (Shift.exp hn x) := by
  have he : Shift.Bracket (A.K 2) (A.K i) 0 0 :=
    ⟨fun x => by simp [h.kk 2 i],fun x => by simp,fun x => by simp⟩
  simpa only [LinearMap.zero_apply,add_zero] using he.conjugate hn x

/-- The form agrees with the physical reflection form on primaries. -/
def radialForm (A : Action W) (B : Form W) (hn : Shift.Nil (A.K 2)) : Form W :=
  B.compl₁₂ (Shift.exp hn) (Shift.exp hn)

theorem radialForm_primary (hn : Shift.Nil (A.K 2)) (hp : A.Primary d x)
    (hq : A.Primary p y) : A.radialForm B hn x y = B x y := by
  change B (Shift.exp hn x) (Shift.exp hn y) = _
  rw [Shift.exp_fixed hn (hp.kill 2),Shift.exp_fixed hn (hq.kill 2)]

theorem Plane.radial (hb : A.Plane B) (h : A.Law) (hn : Shift.Nil (A.K 2)) :
    A.Radial (A.radialForm B hn) := by
  refine ⟨⟨fun x y => hb.symm _ _,fun x hx => hb.pos _ (fun he => hx (Shift.exp_zero hn he))⟩,?_⟩
  intro i x y
  change B (Shift.exp hn (A.P i x)) (Shift.exp hn y) =
    B (Shift.exp hn x) (Shift.exp hn (A.K i y))
  rw [h.lower_commutes,hb.symm (Shift.exp hn x)]
  by_cases hi : i = 2
  · subst i
    rw [h.normal_bracket.conjugate hn,hb.normal,hb.symm]
    rfl
  rw [(h.tangent_bracket hi).conjugate hn,hb.tangent i hi,hb.symm,LinearMap.smul_apply,
    LinearMap.neg_apply,neg_smul,sub_eq_add_neg,sub_eq_add_neg]


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
