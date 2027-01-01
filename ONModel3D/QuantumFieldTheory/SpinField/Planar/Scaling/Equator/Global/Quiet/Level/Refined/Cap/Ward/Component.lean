module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Disk
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Frame
import Mathlib.Tactic.FinCases

/-! An axial component need not be normalized or unique. The two sides of
a disk will be read with the same component. The actual stress tensor
provides one such component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real Set Metric
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (axis)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (Eigen Lowest spatial)
open Scalar (Test)
open scoped Topology RealInnerProductSpace Matrix

variable {Q : FieldLaw 2} {Δ c : ℝ} {f : RealTest} {r : Spacing}
local notation "G" => Stress.magneticExtension (normalizedKernel Q)

structure Component (Q : FieldLaw 2) (Δ : ℝ) where
  system : Radial.System Q Δ
  joint : Vertex.Joint Q
  vector : space Q Δ
  eigen : Eigen (Stress.magneticExtension (normalizedKernel Q)) Δ 3 vector
  lowest : Lowest vector
  fixed : ∀ B : Stress.Tensor, B.transpose * B = 1 → B.mulVec (axis 0) = axis 0 →
    spatial (Stress.magneticExtension (normalizedKernel Q)) Δ B vector = vector

def Tensor.component (T : Tensor Q Δ) : Component Q Δ where
  system := T.system
  joint := T.joint
  vector := (T.tensor 0 0).val
  eigen := (T.tensor 0 0).property.1
  lowest := (T.tensor 0 0).property.2
  fixed B hB he := by
    have h := T.spin.turn B hB 0 0
    simp only [axis,Matrix.mulVec_single_one] at he
    have hi (k : Fin 3) : B k 0 = if k = 0 then 1 else 0 := by
      simpa only [Matrix.col_apply,Pi.single_apply] using congrFun he k
    rw [h]
    simp [Rigid.Special.Parity.rotate,hi,ite_smul]

namespace Component

variable (T : Component Q Δ)

def insertion (r : Spacing) (y : ℂ) : Radial.Ambient Q :=
  -Vertex.insertion T.system T.joint T.vector (planeLift y) r

def density (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) (y : ℂ) : ℝ :=
  ⟪T.insertion (aperture f) y,packet T.system c f hf⟫

theorem density_eq (c : ℝ) (hf : HasCompactSupport ⇑f) (h : Clear r f) (y : ℂ) :
    T.density c f hf y = ⟪T.insertion r y,packet T.system c f hf⟫ := by
  rw [density,insertion,insertion,inner_neg_left,inner_neg_left]
  exact congrArg Neg.neg (Vertex.insertion_change T.system T.joint T.eigen
    (packet_outside _ _ _ _ (h.aperture.remote y)) (packet_outside _ _ _ _ (h.remote y)))

variable (z : ℂ) (R : ℝ)

def response (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :=
  ∫ y in ball z R, weight z R y * T.density c f hf y

def diagonal (a : Test Q c) :=
  T.response z R c (pair a.f) (pair_compact a.support) / ‖a.wave‖^2

end Component

theorem Tensor.component_read (T : Tensor Q Δ) (z : ℂ) (R : ℝ) :
    (∀ c f hf, T.component.response z R c f hf = T.response z R c f hf) ∧
      ∀ a : Test Q c, T.component.diagonal z R a = T.diagonal z R a :=
  ⟨fun _ _ _ => rfl,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
