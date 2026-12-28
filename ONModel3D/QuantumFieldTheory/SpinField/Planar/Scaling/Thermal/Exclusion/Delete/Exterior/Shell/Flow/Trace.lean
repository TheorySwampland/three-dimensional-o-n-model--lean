module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Linear

/-! For a symmetric traceless stress reading the symmetric traceless
strain contracts as the full gradient. A conformal Killing field gives
zero in this contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff
open Stress (Tensor)
open Stress.Fixed (contraction contraction_trace_adjustment)
open Stress.WardFlux.Single (Killing)

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}
variable {S : Finset (Point 2)} {Q : Tensor}

def strain (V : Point 2 → Point 2) (x : Point 2) : Tensor :=
  Matrix.of fun a b => (jac V x a b + jac V x b a)/2

def shear (V : Point 2 → Point 2) (x : Point 2) : Tensor :=
  strain V x - ((strain V x).trace / 3) • (1 : Tensor)

theorem symmetric_sum (hs : Q.IsSymm) (f : Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ b, Q a b * f b a = ∑ a, ∑ b, Q a b * f a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show Q b a = Q a b from congrArg (fun R : Tensor => R a b) hs]

theorem shear_pair (hs : Q.IsSymm) (ht : Q.trace = 0) (V : Point 2 → Point 2) (x : Point 2) :
    contraction Q (shear V x) = ∑ a, ∑ b, Q a b * jac V x a b := by
  rw [shear,contraction_trace_adjustment,ht,mul_zero,sub_zero]
  simp only [contraction,strain,Matrix.of_apply,← mul_div_assoc,mul_add,
    ← Finset.sum_div,Finset.sum_add_distrib]
  rw [symmetric_sum hs (jac V x)]
  ring

theorem killing_zero (hs : Q.IsSymm) (ht : Q.trace = 0)
    {V : Point 2 → Point 2} (hv : Killing V) (x : Point 2) :
    ∑ a, ∑ b, Q a b * jac V x a b = 0 := by
  obtain ⟨d,hd⟩ := hv x
  have he : (∑ a, ∑ b, Q a b * (jac V x a b + jac V x b a)) = 0 := by
    simp only [hd,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,← Finset.sum_mul]
    rw [show ∑ a, Q a a = 0 from ht,zero_mul]
  simp only [mul_add,Finset.sum_add_distrib] at he
  rw [symmetric_sum hs (jac V x)] at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
