module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Detection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Physical
import Mathlib.Tactic.Linarith

/-! Detect both types of rigid shell test by their one-point function. The rotation case has one extra vector index, so its minimum spin drops by one. -/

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


open Selection.Network.Flow (Spectrum)

variable {s}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Test s d E} {m : Fin 2} {k : ℕ} {q : ℝ}
    (h : Spectrum Q Δ)

include h

theorem kernel_of_spin [FiniteDimensional ℝ E] (hk : (k:ℝ) ≤ q)
    {u : E} (hu : u ∈ silent T m (Δ+k)) (he : T.motion.angle.C u = Triple.weight q • u) :
    u ∈ kernel T m := by
  obtain ⟨w,hw,hr⟩ := hu
  have hz := Grade.silent_zero s.geometry.conformal s.geometry.bounded h.small
    (Grade.bottom h) k hk hw (hr.spin he)
  subst w
  exact hr

local notation "A" => Motion.angle (base s d)
variable {v : Primary (magneticExtension (normalizedKernel Q)) Δ d}
    (he : (base s d).angle.C v = (q*(q+1)) • v) (hz : (base s d).angle.Z v = 0)
include he hz

theorem kernel_force (hk : (k:ℝ) ≤ q-1) {p : Point 2}
    (hu : force A q v p ∈ silent (constant s d) m (Δ+k)) :
    force A q v p ∈ kernel (constant s d) m := by
  let := Ward.Spin.finite s d
  exact kernel_of_spin h hk hu (force_spin A he hz p)

theorem kernel_torque (hk : (k:ℝ) ≤ q-2) {R : Tensor}
    (hu : torque A q v R ∈ silent (linear s d) m (Δ+k)) :
    torque A q v R ∈ kernel (linear s d) m := by
  let := Ward.Spin.finite s d
  have hk' : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  refine (Triple.adjacent (Triple.action A)).image
    (W := silent (linear s d) m (Δ+k)) (s := q-1)
    (fun _ hx _ => stable hx) (by linarith) hu (torque_spin A he hz R) ?_
  intro t ht x hx hs
  refine kernel_of_spin h (q := t) ?_ hx hs
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
