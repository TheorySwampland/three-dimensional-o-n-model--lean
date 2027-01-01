module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Minor
import Mathlib.Tactic.Abel

/-! In the Casimir sum the signed minors can be moved across the
intertwiner by transposing the frame. This proves covariance for
both connected components of the orthogonal group. -/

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

theorem redo (hB : B.transpose * B = 1) (v : Primary K₀ Δ d) :
    frame s hB (frame s (transpose hB) v) = v := by
  apply Subtype.ext
  apply inner_vector_ext
  intro a
  rw [frame_val,frame_val,spatial_adjoint s.geometry.conformal hB,
    spatial_inner s.geometry.conformal (transpose hB)]

theorem action_generator (hB : B.transpose * B = 1) {i j : Fin 3} (h : i ≠ j)
    (v : Primary K₀ Δ d) :
    frame s hB (J s.geometry.conformal s.geometry.bounded d h v) =
      minor B 0 1 i j • (A).X (frame s hB v) +
      minor B 0 2 i j • (A).Y (frame s hB v) +
      minor B 1 2 i j • (A).Z (frame s hB v) := by
  have he := congrArg (frame s hB) (generator_action s (transpose hB) h (frame s hB v))
  simp only [undo s hB,map_add,map_smul,redo s hB,minor_transpose] at he
  exact he

theorem covariant (hB : B.transpose * B = 1) (v : Primary K₀ Δ d) :
    (A).C (frame s hB v) = frame s hB ((A).C v) := by
  have hx : (0 : Fin 3) ≠ 1 := by decide
  have hy : (0 : Fin 3) ≠ 2 := by decide
  have hz : (1 : Fin 3) ≠ 2 := by decide
  simp only [StressTensor.Unitarity.Angular.C,angles,map_sub,map_neg]
  rw [generator_action s hB hx v,generator_action s hB hy v,generator_action s hB hz v,
    action_generator s hB hx (J s.geometry.conformal s.geometry.bounded d hx v),action_generator s hB hy (J s.geometry.conformal s.geometry.bounded d hy v),
    action_generator s hB hz (J s.geometry.conformal s.geometry.bounded d hz v)]
  simp only [angles,map_add,map_smul]
  abel

theorem frame_eigen (hB : B.transpose * B = 1) {v : Primary K₀ Δ d}
    {a : ℝ} (hv : (A).C v = a • v) :
    (A).C (frame s hB v) = a • frame s hB v := by
  rw [covariant,hv,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
