module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Diameter
import StressTensor.TwoPoint.Average

/-! Testing the first two coordinate directions already detects a
rotation-covariant traceless tensor response. Its trace on nonsymmetric
or nonsplit probes is immaterial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open Fixed (polarization)
open StressTensor.TwoPoint (axis_evaluation axis_radius)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (transform)

variable {K : Kernel 2} {Δ : ℝ}

def north : Direction := ⟨StressTensor.TwoPoint.axis, axis_radius⟩
def east : Direction := ⟨![0,1,0], by norm_num [radius, Fin.sum_univ_succ]⟩

theorem north_east : north.val ⬝ᵥ east.val = 0 := StressTensor.TwoPoint.axis_dot _

def swap : Tensor := !![0,1,0; 1,0,0; 0,0,1]

theorem swap_orthogonal : swap.transpose * swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swap, Matrix.mul_apply, Fin.sum_univ_three, one_apply]

theorem swap_north : swap.mulVec north.val = east.val := by
  funext i
  fin_cases i <;> norm_num [swap, north, east, StressTensor.TwoPoint.axis, mulVec, dotProduct,
    Fin.sum_univ_three]

theorem swap_polarization : transform swap (polarization .diagonal) = -polarization .diagonal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transform, swap, polarization, Matrix.mul_apply, Fin.sum_univ_three]

/-- Linear response of a neutral magnetic diameter to the tensor
polarization at the radial origin. -/
abbrev Response := Direction → Tensor →ₗ[ℝ] ℝ

def Covariant (F : Response) : Prop :=
  ∀ (u v : Direction) (Q : Tensor), Q.transpose * Q = 1 → Q.mulVec u.val = v.val →
    ∀ A : Tensor, F v (Q * A * Q.transpose) = F u A

variable {F : Response}

theorem axis_rule (hf : Covariant F) (A : Tensor) (ht : A.trace = 0) :
    F north A = F north (polarization .diagonal) * A 0 0 := by
  have hi (Q : Tensor) (hQ : Q.transpose * Q = 1) (h : Q.mulVec north.val = north.val)
      (D : Tensor) : F north (transform Q D) = F north D := hf _ _ Q hQ h D
  have he := axis_evaluation (F north) (map_add _) (fun a D => map_smul _ a D) hi A ht
  have hp := axis_evaluation (F north) (map_add _) (fun a D => map_smul _ a D) hi
    (polarization .diagonal) (by norm_num [polarization, trace, Fin.sum_univ_three])
  rw [hp, he]
  norm_num [polarization]

theorem response_zero (hf : Covariant F)
    (hb : F north (polarization .diagonal) = F east (polarization .diagonal))
    (u : Direction) (A : Tensor) (ht : A.trace = 0) :
    F u A = 0 := by
  have he : F east (transform swap (polarization .diagonal)) = F north (polarization .diagonal) :=
    hf north east swap swap_orthogonal swap_north _
  rw [swap_polarization, map_neg] at he
  have hzero : F north (polarization .diagonal) = 0 := by linarith only [he, hb]
  obtain ⟨Q, hQ, hu⟩ := UniqueCFT.exists_orthogonal_of_dotProduct_eq u.val north.val
    (by rw [← radius_sq, ← radius_sq, u.property, north.property])
  have htr : (Q * A * Q.transpose).trace = 0 := by
    rw [trace_mul_cycle, hQ, one_mul, ht]
  rw [← hf u north Q hQ hu, axis_rule hf _ htr, hzero, zero_mul]

theorem response_zero_of_shear (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    (hf : Covariant F) (hr : (fun u => F u (polarization .diagonal)) ∈ closure {f | Reads K Δ f})
    (u : Direction) (A : Tensor) (ht : A.trace = 0) :
    F u A = 0 :=
  response_zero hf (closed_reads_eq hc hb hr north_east) u A ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
