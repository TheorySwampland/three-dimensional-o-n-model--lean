module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A change of coordinates acts on the three infinitesimal planes by
the signed two by two minors. The determinant of the change of
coordinates is unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open Critical Filter
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT (axis)
open Stress.Insertion.Radial
open Thermal.Infrared.Energy (spatial_flow spatial_adjoint)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open scoped RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : System Q Δ)
    {B : Stress.Tensor} {n : ℕ} {z : Config 2 n}
local notation "K₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "A" => angles s.geometry.conformal s.geometry.bounded d

def minor (B : Stress.Tensor) (i j a b : Fin 3) :=
  B i a * B j b - B i b * B j a

theorem minor_transpose (B : Stress.Tensor) (i j a b : Fin 3) :
    minor B.transpose i j a b = minor B a b i j := by
  simp only [minor,Matrix.transpose_apply]
  ring

open Stress.Insertion.Radial (angular)

theorem directions (B : Stress.Tensor) (z : Config 2 n) (i j : Fin 3) :
    B.transpose.mulVec ∘ angular (B.mulVec ∘ z) i j =
      minor B i j 0 1 • angular z 0 1 + minor B i j 0 2 • angular z 0 2 +
        minor B i j 1 2 • angular z 1 2 := by
  funext k r
  simp only [angular,Function.comp_apply,Matrix.mulVec_sub,Matrix.mulVec_smul,axis,
    Matrix.mulVec_single_one,Matrix.col_apply,Matrix.transpose_apply,Pi.smul_apply,
    Pi.add_apply,Pi.sub_apply,smul_eq_mul,minor]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  fin_cases r <;> simp <;> ring

theorem coordinates (hB : B.transpose * B = 1) (z : Config 2 n) :
    B.mulVec ∘ (B.transpose.mulVec ∘ z) = z := by
  funext k
  rw [Function.comp_apply,Function.comp_apply,Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp hB,Matrix.one_mulVec]

include s in
theorem minor_action (hB : B.transpose * B = 1) (l : Fin n → Fin 2)
    (hz : Good z) (i j : Fin 3) :
    spatial K₀ Δ B.transpose (M K₀ Δ l z i j) =
      minor B i j 0 1 • M K₀ Δ l (B.transpose.mulVec ∘ z) 0 1 +
      minor B i j 0 2 • M K₀ Δ l (B.transpose.mulVec ∘ z) 0 2 +
      minor B i j 1 2 • M K₀ Δ l (B.transpose.mulVec ∘ z) 1 2 := by
  have h := directions B (B.transpose.mulVec ∘ z) i j
  rw [coordinates hB] at h
  simp only [M,tangent s (transpose hB) l hz,h,map_add,map_smul]

theorem generator_action (hB : B.transpose * B = 1) {i j : Fin 3} (h : i ≠ j)
    (v : Primary K₀ Δ d) :
    J s.geometry.conformal s.geometry.bounded d h (frame s hB v) =
      minor B i j 0 1 • frame s hB ((A).X v) +
      minor B i j 0 2 • frame s hB ((A).Y v) +
      minor B i j 1 2 • frame s hB ((A).Z v) := by
  apply Subtype.ext
  apply inner_vector_ext
  intro a
  rw [vector_eq_state,
    J_state s.geometry.conformal s.geometry.bounded h _ a.label a.good,
    frame_val,spatial_adjoint s.geometry.conformal hB,minor_action s hB _ a.good]
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,frame_val,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    spatial_adjoint s.geometry.conformal hB,spatial_state s.geometry.conformal (transpose hB) _ a.good,
    angles,J_state s.geometry.conformal s.geometry.bounded _ _ _ (a.good.spatial (transpose hB))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
