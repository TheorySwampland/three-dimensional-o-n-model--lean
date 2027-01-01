module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common finite cylinder and an arbitrary finite private reading. Scalar and formal averages use the same cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}

structure Model (Ω : Type) [Fintype Ω] where
  weight : Ω → Direction
  positive : ∀ x, 0 < coeff 0 (weight x)
  total : ∑ x, coeff 0 (weight x) = 1

structure Kernel (Ω I : Type) [Fintype I] where
  prob : Ω → I → ℝ
  nonneg : ∀ x i, 0 ≤ prob x i
  total : ∀ x, ∑ i, prob x i = 1

def report (P : Kernel Ω I) (f : I → Direction) (x : Ω) :=
  ∑ i, C (P.prob x i) * f i

namespace Model
variable (Q : Model Ω)

def base (x : Ω) := coeff 0 (Q.weight x)

def law (F : Ω → Direction) := ∑ x, Q.weight x * F x

def mass (F : Ω → ℝ) := ∑ x, Q.base x * F x

def raw (F : Ω → ℝ) := Q.law (fun x => C (F x))

def density (F : Ω → ℝ) :=
  if Q.mass F = 0 then 1 else C (Q.mass F)⁻¹*Q.raw F

def charge (P : Kernel Ω I) (i : I) := Q.mass (fun x => P.prob x i)

def tilt (P : Kernel Ω I) (i : I) := Q.density (fun x => P.prob x i)

end Model


namespace Model
variable (Q : Model Ω)

theorem law_add (F G : Ω → Direction) : Q.law (F+G) = Q.law F + Q.law G := by
  simp only [law,Pi.add_apply,mul_add,sum_add_distrib]

theorem law_mul (v : Direction) (F : Ω → Direction) :
    Q.law (fun x => F x*v) = Q.law F * v := by
  simp only [law,sum_mul,mul_assoc]

theorem law_sum (F : I → Ω → Direction) :
    Q.law (fun x => ∑ i, F i x) = ∑ i, Q.law (F i) := by
  simp only [law,mul_sum]
  rw [sum_comm]

theorem raw_zero (F : Ω → ℝ) : coeff 0 (Q.raw F) = Q.mass F := by
  simp only [raw,law,mass,base,map_sum,coeff_mul_C]

theorem density_zero (F : Ω → ℝ) : coeff 0 (Q.density F) = 1 := by
  rw [density]
  split
  · simp
  rename_i h
  rw [coeff_C_mul,Q.raw_zero,inv_mul_cancel₀ h]

theorem mass_nonneg {F : Ω → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ Q.mass F :=
  sum_nonneg fun x _ => mul_nonneg (Q.positive _).le (h x)

theorem charge_nonneg (P : Kernel Ω I) (i : I) : 0 ≤ Q.charge P i :=
  Q.mass_nonneg fun x => P.nonneg x i

end Model


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
