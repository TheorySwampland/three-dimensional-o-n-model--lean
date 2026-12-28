module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Power

/-! # Exact change of origin for a symmetric cubic -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Discrete (diff)
open Detector (point)
open QFTInfra.Foundation
open scoped ContDiff Topology

open Construction.Displacement renaming step → axisStep
open Construction.Displacement (step_mem negative_mem)

variable {a : Spacing} {f g : Site → ℝ} {B C : ℝ} {n : ℕ}

open Discrete.Cover.Interpolation (P)

variable {b : Fin 3 → ℝ} {A : Fin 3 → Fin 3 → ℝ} {D : Fin 3 → Fin 3 → Fin 3 → ℝ}

def row (a : Spacing) (z : Site) (p : Point 2) (b : Fin 3 → ℝ) : ℝ :=
  ∑ j, (p j - point a z j) * b j

variable (a : Spacing) (z : Site) (p : Point 2)

theorem row_add (b c : Fin 3 → ℝ) :
    row a z p (fun j => b j + c j) = row a z p b + row a z p c := by
  simp only [row,mul_add,Finset.sum_add_distrib]

theorem row_mul (d : ℝ) (b : Fin 3 → ℝ) :
    row a z p (fun j => d * b j) = d * row a z p b := by
  simp only [row,Finset.mul_sum,mul_left_comm _ d]

theorem row_sub (b c : Fin 3 → ℝ) :
    row a z p (fun j => b j - c j) = row a z p b - row a z p c := by
  simp only [row,mul_sub,Finset.sum_sub_distrib]

theorem row_shift (i : Fin 3) (b : Fin 3 → ℝ) :
    row a z p b = row a (z + axisStep i) p b + a.val * b i := by
  have he (j) : (p j-point a z j)*b j =
      (p j-point a (z+axisStep i) j)*b j + if i=j then a.val * b j else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [point,Pi.add_apply,Int.cast_add,Construction.Displacement.step_self,
        Int.cast_one,ite_true]
      ring
    simp only [point,Pi.add_apply,Construction.Displacement.step_other hij,
      add_zero,ite_eq_right hij]
  rw [row,row,Finset.sum_congr rfl (fun j _ => he j), Finset.sum_add_distrib,
    Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]

theorem row_poly (c : ℝ) (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (D : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    P a z c b A D p = c + row a z p b + row a z p (fun i => row a z p (A i)) +
      row a z p (fun i => row a z p (fun j => row a z p (D i j))) := by
  change c + row a z p (fun i => b i + row a z p
    (fun j => A i j + row a z p (D i j))) = _
  simp only [row_add,add_assoc]

theorem translate (i : Fin 3) (c : ℝ) (b : Fin 3 → ℝ)
    (hA : ∀ j, A j i = A i j)
    (hD : ∀ j k, D j k i = D i j k) (hE : ∀ j k, D j i k = D i j k) :
    P a z c b A D p = P a (z+axisStep i)
      (c + a.val*b i + a.val^2*A i i + a.val^3*D i i i)
      (fun j => b j + (2*a.val)*A i j + (3*a.val^2)*D i i j)
      (fun j k => A j k + (3*a.val)*D i j k) D p := by
  have he (j) : D j i = D i j := funext (hE j)
  simp only [row_poly,row_shift a z p i,row_add,row_mul,hA,hD,he]
  ring

theorem subtract (c c' : ℝ) (b b' : Fin 3 → ℝ) (A A' : Fin 3 → Fin 3 → ℝ)
    (D D' : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    P a z c b A D p - P a z c' b' A' D' p =
      P a z (c-c') (fun j => b j-b' j) (fun j k => A j k-A' j k)
        (fun j k l => D j k l-D' j k l) p := by
  simp only [row_poly,row_sub]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic
end
