module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Tariff
import Mathlib.Tactic.Positivity

/-! Bound all magnetic wall updates with a prescribed ratio of physical radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Reference Recovery.Letter
open Block (width center region)
open Layout (Room diameter)
open scoped Classical

variable {m N L j d r : ℕ} {p x : Site} {a : Signal.Mark} {ρ q : Spacing}

open Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Equator.Rigid (axialUnit)
open Selection.Observation.Estimate
open Layout (Room)
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {α C M D : ℝ}

def Uniform (hν : IsFreeBoundaryState betaChi ν) (ρ : Spacing) (D : ℝ) : Prop :=
  ∀ {r : ℕ} {x : Site} {q : Spacing}, 2 ≤ r → x ∈ box (r/2) →
    r ≤ meshRadius q → (meshRadius q:ℝ) ≤ price ρ * r →
    ∀ i, Test (predict r ((axialUnit hν q).val • Magnet.spinAt x i)) D

theorem uniform (hν : IsFreeBoundaryState betaChi ν)
    (hh : ∃ α C, Growth ν α C) (ρ : Spacing) :
    ∃ D ≥ (1:ℝ), Uniform hν ρ D := by
  obtain ⟨α,C,ha⟩ := hh
  obtain ⟨H,hH,hp⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  obtain ⟨M,hM,hc⟩ := Single.center_upper ha hH hp
  have hC := ha.constant_pos
  refine ⟨max 1 (M*(C*3)*(2*(C*price ρ))),le_max_left ..,?_⟩
  intro r x q hr hx hl hu i
  have he := Magnet.unit_bound hν q ha (by omega : 1 ≤ r) hl hu
  have hb := (IsBoundedObservable.of_continuous (Magnet.continuous_spinAt x i)).smul
    (axialUnit hν q).val
  refine ⟨(hb.gibbsAverage (box (r-1))).1,fun σ => ?_⟩
  rw [Magnet.scaled,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (axialUnit hν q).property]
  refine le_trans ?_ (le_max_right ..)
  refine (mul_le_mul_of_nonneg_left
    (Magnet.remote ha hc hM hr hx i σ) (axialUnit hν q).property.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation
end
