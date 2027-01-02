module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Axis
import Mathlib.Tactic.Ring

/-! Translation and rotation velocities contract the second free index of the axial slice. Each coefficient has the same coupled spin. -/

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


open Triple (arm arm_spin)
open Ward.Spin (casimir casimir_apply)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {q : ℝ} {u : E}

def force (q : ℝ) (u : E) (v : Point 2) : Triple.Space E :=
  ∑ b, v b • arm A q u b

def torque (q : ℝ) (u : E) (R : Tensor) : Triple.Space (Triple.Space E) :=
  WithLp.toLp 2 fun i => force A q u (R.col i)

theorem sum_index (w : Fin 3 → Triple.Space E) (i : Fin 3) :
    (∑ j, w j) i = ∑ j, w j i :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => E) i) w Finset.univ

theorem force_apply (v : Point 2) (i : Fin 3) :
    force A q u v i = ∑ j, v j • panel A q u i j := by
  exact sum_index (fun j => v j • arm A q u j) i

theorem torque_apply (R : Tensor) (x : Point 2) (i : Fin 3) :
    applyPosition x (torque A q u R) i = ∑ j, R.mulVec x j • panel A q u i j := by
  refine (sum_index (fun k => x k • force A q u (R.col k)) i).trans ?_
  change (∑ k, x k • force A q u (R.col k) i) = _
  simp only [force_apply,Matrix.col_apply,Matrix.mulVec,dotProduct,Finset.smul_sum,
    Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact smul_comm (x k) (R j k) (panel A q u i j)

variable (he : A.C u = (q*(q+1)) • u) (hz : A.Z u = 0)
include he hz

theorem force_spin (v : Point 2) :
    (Triple.action A).C (force A q u v) = ((q-1)*((q-1)+1)) • force A q u v := by
  rw [← casimir_apply,force,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,casimir_apply,arm_spin A he hz,smul_comm]

theorem torque_spin (R : Tensor) :
    Triple.M (Triple.action A) (torque A q u R) =
      ((q-1)*((q-1)+1)) • torque A q u R :=
  PiLp.ext fun i => force_spin A he hz (R.col i)
end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
