module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The signed permutation of physical coordinates fixes the
fourth coordinate of the ambient sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


open Planar.Recovery.Letter.Restart.Symmetry (Signed point point_linear)

abbrev Rotation := Planar.Recovery.Letter.Restart.Symmetry.Space


def extend (p : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun := Fin.snoc (α := fun _ : Fin 4 => Fin 4) (fun i => (p i).castSucc) (Fin.last 3)
  invFun := Fin.snoc (α := fun _ : Fin 4 => Fin 4) (fun i => (p.symm i).castSucc) (Fin.last 3)
  left_inv i := by cases i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,Equiv.symm_apply_apply]
  right_inv i := by cases i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,Equiv.apply_symm_apply]

def route (π : Rotation) : Signed (Fin 4) :=
  ⟨extend (π⁻¹).perm, Fin.snoc (α := fun _ : Fin 4 => Bool) (π⁻¹).flip false⟩

def turn (π : Rotation) : Space ≃ₗᵢ[ℝ] Space where
  toFun z := toLp 2 ((route π).vector z.ofLp)
  invFun z := toLp 2 (((route π)⁻¹).vector z.ofLp)
  left_inv z := by
    change toLp 2 ((Signed.action Neg.neg neg_neg (route π))
      ((Signed.action Neg.neg neg_neg (route π)).symm z.ofLp)) = z
    rw [Equiv.apply_symm_apply,toLp_ofLp]
  right_inv z := by
    change toLp 2 ((Signed.action Neg.neg neg_neg (route π)).symm
      ((Signed.action Neg.neg neg_neg (route π)) z.ofLp)) = z
    rw [Equiv.symm_apply_apply,toLp_ofLp]
  map_add' x y := by
    ext i
    simp [Signed.vector_apply,mul_add]
  map_smul' a x := by
    ext i
    simp [Signed.vector_apply,mul_left_comm]
  norm_map' z := by
    change ‖(toLp 2 ((route π).vector z.ofLp) : Space)‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simpa only [ofLp_toLp,Signed.vector_apply,mul_pow,Signed.sign_sq,one_mul] using
      Equiv.sum_comp (route π).perm (fun i => (z i)^2)

theorem turn_apply (π : Rotation) (z : Space) (i : Fin 4) :
    turn π z i = (route π).sign i * z ((route π).perm i) := Signed.vector_apply ..

theorem turn_last (π : Rotation) (z : Space) : turn π z 3 = z 3 := by
  rw [turn_apply]
  change (route π).sign (Fin.last 3) * z ((route π).perm (Fin.last 3)) = _
  simp only [route,Signed.sign,extend,Equiv.coe_fn_mk,Fin.snoc_last,Bool.false_eq_true,
    ite_false,one_mul]
  rfl

theorem turn_cast (π : Rotation) (z : Space) (i : Fin 3) :
    turn π z i.castSucc = (π⁻¹).sign i * z ((π⁻¹).perm i).castSucc := by
  rw [turn_apply]
  simp [route,Signed.sign,extend]

theorem turn_north (π : Rotation) : turn π north = north := by
  have hn (i : Fin 3) : north i.castSucc = 0 := by fin_cases i <;> rfl
  ext i
  cases i using Fin.lastCases with
  | last => exact turn_last π north
  | cast i => rw [turn_cast,hn,hn,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
