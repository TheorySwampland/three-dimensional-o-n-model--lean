module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Image.Represent
import Mathlib.Tactic.Linarith

/-! The linear form of the physical quarter map on all operators,
with the adjoint in the modular test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest

open UniqueCFT.Modular
open Cap.Row (self)
open scoped Topology Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}

theorem reach (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (h : Y ∈ B) :
    Reach (fun t => unitary (standard u v) t) (Y Ω) (Quarter.test u v (star Y) (π/2)) (π/2) := by
  simpa only [star_star] using Gap.reaches u v (star_mem h)

def map (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) : B.toStarSubalgebra →ₗ[ℂ] H where
  toFun X := Quarter.test u v (star X.val) (π/2)
  map_add' X Y := by
    let V := fun t => (unitary (standard u v) t).toLinearIsometry
    have e := reach u v (show X.val ∈ B from X.property)
    have f := Row.reach_scale (V := V) (reach u v (show Y.val ∈ B from Y.property)) (-1:ℂ)
    rw [neg_smul,one_smul,neg_smul,one_smul] at f
    have g := Reach.sub (U := V) e f
    rw [sub_neg_eq_add,sub_neg_eq_add] at g
    exact Scalar.unique (V := V) (fun _ => motion_zero ..) (half_pos Real.pi_pos)
      (reach u v (show (X+Y).val ∈ B from (X+Y).property)) g
  map_smul' c X := by
    let V := fun t => (unitary (standard u v) t).toLinearIsometry
    exact Scalar.unique (V := V) (fun _ => motion_zero ..) (half_pos Real.pi_pos)
      (reach u v (show (c • X).val ∈ B from (c • X).property))
      (Row.reach_scale (V := V) (reach u v (show X.val ∈ B from X.property)) c)

theorem on_self (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (X : self B) :
    map u v ⟨X.val,X.property.1⟩ = Row.quarter u v X := by
  change Quarter.test u v (star X.val) (π/2) = _
  rw [X.property.2]
  rfl

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem real (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (X Y : self B) :
    (⟪Row.quarter u v X,Row.quarter u v Y⟫_ℂ).im = 0 := by
  have w : Cyclic B.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  obtain ⟨Z,_,hz⟩ := Pass.change_side u v w Y
  have hh := Image.real u v (Z := fun _ => X) tendsto_const_nhds Z
  change Row.opposite u v Z = _ at hz
  rw [hz] at hh
  exact (congrArg Complex.im hh).trans (Complex.ofReal_im _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest
end
