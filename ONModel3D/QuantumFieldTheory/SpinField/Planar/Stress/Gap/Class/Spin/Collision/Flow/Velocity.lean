module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Puncture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Linear
import Mathlib.Tactic.Ring

/-! The two-center conformal field has the identity as linear part
at the origin. Its remaining Jacobian is homogeneous of degree one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Tier.Ward (Velocity)
open WardFlux (jac jac_id jac_special specialField specialFrame)
open WardFlux.Single (Killing)
open scoped ContDiff

theorem drift_form (b : Point 2) :
    drift b = ∑ i, b i • (Velocity.K i).field := by
  funext x
  rw [Finset.sum_apply]
  rfl

theorem field_form (z : Point 2) : field z = Velocity.D.field + drift (inversion z) := by
  rw [field,drift_form]

theorem drift_smooth (b : Point 2) : ContDiff ℝ ∞ (drift b) :=
  ContDiff.sum fun i _ => ((Velocity.K i).smooth).const_smul (b i)

theorem field_smooth (z : Point 2) : ContDiff ℝ ∞ (field z) := by
  rw [field_form]
  exact Velocity.D.smooth.add (drift_smooth _)

theorem field_killing (z : Point 2) : Killing (field z) := by
  rw [field_form]
  refine Velocity.D.killing.add ?_ Velocity.D.smooth (drift_smooth _)
  let b := inversion z
  have hs (i : Fin 3) : ContDiff ℝ ∞ (b i • (Velocity.K i).field) :=
    (Velocity.K i).smooth.const_smul (b i)
  have hk (i : Fin 3) : Killing (b i • (Velocity.K i).field) :=
    (Velocity.K i).killing.smul (Velocity.K i).smooth (b i)
  rw [drift_form,Fin.sum_univ_three]
  exact ((hk 0).add (hk 1) (hs 0) (hs 1)).add (hk 2) ((hs 0).add (hs 1)) (hs 2)

theorem jac_drift (b x : Point 2) (a c : Fin 3) :
    jac (drift b) x a c = ∑ i, b i * jac (Velocity.K i).field x a c := by
  have hs (i : Fin 3) : ContDiff ℝ ∞ (b i • (Velocity.K i).field) :=
    (Velocity.K i).smooth.const_smul (b i)
  rw [drift_form,Fin.sum_univ_three,Fin.sum_univ_three,
    Killing.jac_add (V := b 0 • (Velocity.K 0).field + b 1 • (Velocity.K 1).field)
      ((hs 0).add (hs 1)) (hs 2),Killing.jac_add (hs 0) (hs 1),
    Killing.jac_smul (Velocity.K 0).smooth,Killing.jac_smul (Velocity.K 1).smooth,
    Killing.jac_smul (Velocity.K 2).smooth]

theorem jac_special_scale (i : Fin 3) (x : Point 2) (t : ℝ) (a b : Fin 3) :
    jac (Velocity.K i).field (t • x) a b = t * jac (Velocity.K i).field x a b := by
  have he (v : Point 2) : jac (Velocity.K i).field v a b =
      -jac (fun w => specialField w i) v a b := by
    simp only [Velocity.field,jac,Pi.neg_apply,fderiv_fun_neg,neg_apply]
  rw [he,he,jac_special,jac_special]
  simp only [specialFrame,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,
    Pi.smul_apply,smul_eq_mul]
  split <;> ring

theorem jac_field (z x : Point 2) (t : ℝ) (a b : Fin 3) :
    jac (field z) (t • x) a b =
      (if a = b then 1 else 0) + t * jac (drift (inversion z)) x a b := by
  rw [field_form,Killing.jac_add Velocity.D.smooth (drift_smooth _),Velocity.field,jac_id,
    jac_drift,jac_drift,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [jac_special_scale,mul_left_comm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow
end
