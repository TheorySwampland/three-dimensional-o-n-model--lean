module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition
import Mathlib.Tactic.Ring

/-! Separate the scalar weight three from the linear action on the
nine measured components. The entire remaining action carries one
power of the path parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow

open QFTInfra.Foundation QFTInfra.CFT
open WardFlux (jac)
open Tower.Charge (skew variation)

abbrev Components := Fin 3 × Fin 3 → ℝ

def rate (b x : Point 2) := ∑ i, jac (drift b) x i i

def coefficient (b x : Point 2) (s : Fin 3 × Fin 3) (i j : Fin 3) :=
  variation (drift b) x (Insertion.pair s) i j / 2

def effect (b x : Point 2) (Y : Components) : Components :=
  fun s => rate b x * Y s + ∑ i, ∑ j, coefficient b x s i j * Y (i,j)

theorem effect_smul (b x : Point 2) (Y : Components) (t : ℝ) :
    effect b x (t • Y) = t • effect b x Y := by
  funext s
  simp only [effect,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  · ring
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem trace_field (z x : Point 2) (t : ℝ) :
    (∑ i, jac (field z) (t • x) i i) = 3 + t * rate (inversion z) x := by
  simp only [jac_field,ite_true,Finset.sum_add_distrib,← Finset.mul_sum,rate]
  norm_num

theorem skew_field (z x : Point 2) (t : ℝ) :
    skew (field z) (t • x) = t • skew (drift (inversion z)) x := by
  ext i j
  simp only [skew,jac_field,Matrix.smul_apply,smul_eq_mul,eq_comm (a := j) (b := i)]
  ring

theorem variation_field (z x : Point 2) (t : ℝ) (A : Tensor) :
    variation (field z) (t • x) A = t • variation (drift (inversion z)) x A := by
  rw [variation,variation,skew_field,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem field_effect (z x : Point 2) (t : ℝ) (Y : Components) (s : Fin 3 × Fin 3) :
    (∑ i, jac (field z) (t • x) i i) * Y s +
      (∑ i, ∑ j, variation (field z) (t • x) (Insertion.pair s) i j / 2 * Y (i,j)) =
      3 * Y s + t * effect (inversion z) x Y s := by
  rw [trace_field,variation_field,effect,mul_add,add_mul,mul_assoc t,add_assoc]
  rw [add_right_inj,add_right_inj]
  simp only [coefficient,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow
end
