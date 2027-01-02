module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Generator
import Mathlib.Tactic.FinCases

/-! The rotation law of a primary extends to any number of free vector indices, with the same plane-generator convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter
open Stress (Tensor magneticExtension radialCut)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective frame_good size_frame)
open Stress.WardFlux (radialFactor gate gate_smooth)
open Stress.WardFlux.Single (bell Captures interior_bell)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open StressTensor.Unitarity (Angular)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d e : ℝ} {B : Tensor} {n : ℕ} {a b : Fin 3}
    {x y : Point 2} {z : Config 2 n}
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary (magneticExtension (normalizedKernel Q)) Δ d
local notation "T₀" => Triple.Space (Primary (magneticExtension (normalizedKernel Q)) Δ d)
variable (s : System Q Δ)


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Derivative (F : ∀ B : Tensor, B.transpose * B = 1 → Module.End ℝ E)
    (h : a ≠ b) (A : Module.End ℝ E) : Prop :=
  ∀ v, HasDerivAt (fun t => F (planeFrame a b (-t)) (plane_orthogonal h (-t)) v) (A v) 0

structure Motion (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  angle : Angular E
  move : ∀ B : Tensor, B.transpose * B = 1 → Module.End ℝ E
  start : ∀ v, move 1 (by simp) v = v
  X : Derivative move (by decide : (0:Fin 3) ≠ 1) angle.X
  Y : Derivative move (by decide : (0:Fin 3) ≠ 2) angle.Y
  Z : Derivative move (by decide : (1:Fin 3) ≠ 2) angle.Z

variable (D : Motion E)

theorem initial (h : a ≠ b) (x : E) :
    D.move (planeFrame a b (-0)) (plane_orthogonal h (-0)) x = x := by
  have he : planeFrame a b (-0) = 1 := by simp [planeFrame]
  exact (congrArg (fun C : {B : Tensor // B.transpose * B = 1} => D.move C.val C.property x)
    (Subtype.ext he : (⟨_,plane_orthogonal h (-0)⟩ : {B : Tensor // B.transpose * B = 1}) =
      ⟨1,by simp⟩)).trans (D.start x)

theorem derivative {J : Module.End ℝ E} (h : a ≠ b) (hd : Derivative D.move h J) :
    Derivative (fun B hB => Triple.carry B (D.move B hB)) h (Triple.generator J a b) := by
  intro v
  exact Triple.carry_deriv a b
    (fun t => D.move (planeFrame a b (-t)) (plane_orthogonal h (-t))) J
    (initial D h) hd v

def Motion.next : Motion (Triple.Space E) where
  angle := Triple.action D.angle
  move B hB := Triple.carry B (D.move B hB)
  start := Triple.carry_one _ D.start
  X := derivative D _ D.X
  Y := derivative D _ D.Y
  Z := derivative D _ D.Z

def base (d : ℝ) : Motion (Primary G₀ Δ d) where
  angle := angles s.geometry.conformal s.geometry.bounded d
  move _ hB := frame s hB
  start v := by
    apply Subtype.ext
    have he := turn_zero s.geometry.conformal (by decide : (0:Fin 3) ≠ 1) v.val
    rw [Ward.Spin.frame_val]
    simpa only [turn,planeFrame,Real.cos_zero,sub_self,zero_smul,Real.sin_zero,add_zero] using he
  X := motion_velocity s.geometry.conformal s.geometry.bounded (by decide : (0:Fin 3) ≠ 1)
  Y := motion_velocity s.geometry.conformal s.geometry.bounded (by decide : (0:Fin 3) ≠ 2)
  Z := motion_velocity s.geometry.conformal s.geometry.bounded (by decide : (1:Fin 3) ≠ 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
