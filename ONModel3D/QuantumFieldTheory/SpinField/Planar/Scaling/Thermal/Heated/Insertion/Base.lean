module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Measured
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The critical data of the insertion limit. All meshes with one critical
magnetic law share the same good doses, at which the denominators of the
compact tables survive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Exterior hiding insertion truncate
open Dose (OneArm)
open Equator.Rigid (Measured)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {Q : FieldLaw 2}

/-- The critical hypotheses, without a choice of a mesh. -/
structure Base (ν : State) (S : LatticeFamily) (hS : IsRawField S) (p : RealTest) : Prop where
  free : IsFreeBoundaryState betaChi ν
  nonzero : p ≠ 0
  measured : Measured ν S p
  flow : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Dose.Transport.Flow ν k C

namespace Base

variable (h : Base ν S hS p)
include h

theorem recovers : Bond.Recovers ν hS p :=
  (Dose.Recovery.annularSource h.free hS h.nonzero h.measured).recovers h.free

theorem oneArm : OneArm ν := by
  obtain ⟨_,hV,hv⟩ := Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  exact Dose.oneArm_of_cost h.free hV (eventually_atTop.mpr ⟨2,hv⟩)

/-- A mesh with the critical magnetic law Q. -/
def Mesh (_ : Base ν S hS p) (Q : FieldLaw 2) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) : Prop :=
  StrictMono u ∧ HasFieldLimit atTop
    (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) Q

theorem meshes {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} (h₁ : h.Mesh Q u hu)
    (h₂ : h.Mesh Q v hv) : Meshes ν S hS p u hu v hv := by
  obtain ⟨k,C,hC,hf⟩ := h.flow
  have hs := Dose.Recovery.annularSource h.free hS h.nonzero h.measured
  exact ⟨h.free,h.nonzero,h.recovers,
    Axis.isotropic h.free h.nonzero h.measured h.recovers hC hf,h.flow,h₁.1,h₂.1,
    joint hS p h₁.2.1 h₂.2.1,prepared h.free h.nonzero hs hC hf h₁.1 h₂.1 h₁.2 h₂.2,
    Spin.spins h.free hS h.nonzero Current.bounded_twist h₁.1 h₂.1 h₁.2 h₂.2⟩

/-- The good doses are common to all meshes with the law Q. -/
theorem doses {v : ℕ → ℕ} {hv : ∀ i, 0 < v i} (h₀ : h.Mesh Q v hv) :
    ∃ b : ℕ → ℕ → ℝ, Dense {t : ℝ | ∀ M, total (b M) t ≠ 0} ∧
      ∀ (u : ℕ → ℕ) (hu : ∀ i, 0 < u i), h.Mesh Q u hu → ∀ M,
        Controlled (fun i => dressed ν (Unit.T ν) (M+1) (u i) 12 1) (b M) := by
  obtain ⟨b,hd,hb⟩ := (h.meshes h₀ h₀).good
  refine ⟨b,hd,fun u hu h₁ M => ?_⟩
  obtain ⟨c,h₂,h₃⟩ := (h.meshes h₀ h₁).vacuum M
  have he : b M = c := funext fun n => tendsto_nhds_unique ((hb M).1.2 n) (h₂.2 n)
  rwa [he]

end Base

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
