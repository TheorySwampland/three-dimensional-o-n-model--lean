module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Boost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Quarter

/-! Integer spin and imaginary rapidity estimates on the magnetic
primary spaces of one fixed cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open Critical
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)
local notation "K" => Stress.magneticExtension (normalizedKernel Q)
local notation "angles₀" => angles s.geometry.conformal s.geometry.bounded

include s in
theorem finite (d : ℝ) : FiniteDimensional ℝ (Primary K Δ d) := by
  let : FiniteDimensional ℝ (Band K Δ d) := s.finite d
  exact Submodule.finiteDimensional_of_le (primary_le_band K Δ d)

theorem span (d : ℝ) :
    Submodule.span ℝ {v : Primary K Δ d | ∃ m : ℕ,
      (angles₀ d).C v = ((m:ℝ)*(m+1)) • v} = ⊤ := by
  let := finite s d
  apply total (angles₀ d) (turnX s.geometry.conformal s.geometry.bounded d)
  intro v
  have h : (0 : Fin 3) ≠ 1 := by decide
  apply Subtype.ext
  change Stress.Insertion.Radial.turn K Δ 0 1 (-(2*Real.pi)) v.val = v.val
  have he := turn_add s.geometry.conformal h (-(2*Real.pi)) (2*Real.pi) v.val
  rw [neg_add_cancel,turn_zero s.geometry.conformal h,turn_period s.geometry.conformal h] at he
  exact he.symm

variable {d : ℝ} {m : ℕ} {v : Primary (Stress.magneticExtension (normalizedKernel Q)) Δ d}
local notation "A" => angles₀ d

theorem boostX (hv : (A).C v = ((m:ℝ)*(m+1)) • v) :
    ∃ F G : ℝ → Primary K Δ d, F 0 = v ∧ G 0 = 0 ∧ ∀ t : ℝ,
      HasDerivAt F (-(A).X (G t)) t ∧ HasDerivAt G ((A).X (F t)) t ∧
      ‖F t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧ ‖G t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧
      (A).C (F t) = ((m:ℝ)*(m+1)) • F t ∧ (A).C (G t) = ((m:ℝ)*(m+1)) • G t := by
  let := finite s d
  exact boost A hv

theorem boostY (hv : (A).C v = ((m:ℝ)*(m+1)) • v) :
    ∃ F G : ℝ → Primary K Δ d, F 0 = v ∧ G 0 = 0 ∧ ∀ t : ℝ,
      HasDerivAt F (-(A).Y (G t)) t ∧ HasDerivAt G ((A).Y (F t)) t ∧
      ‖F t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧ ‖G t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧
      (A).C (F t) = ((m:ℝ)*(m+1)) • F t ∧ (A).C (G t) = ((m:ℝ)*(m+1)) • G t := by
  let := finite s d
  exact boost_cycle A hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
