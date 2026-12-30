module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Rectangle
import Mathlib.Tactic.FinCases

/-! The Haar patch and its sampled positions on the physical plane.
The axis exchange reverses the order of the two planar coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (place)
open Thermal.Exclusion.Detection.Positive (size square)
open Positive.Rank (Patch)
open Positive.Disk.Split (Mask)
open Equator.Loop.Time.Light.Plane (samplePoint)
open UniqueCFT.Entropy
open Angle (exchange)
open scoped Topology

variable {h : ℕ} {i : ℕ} {t : ℕ → ℝ} {M : ℕ → ℕ} {a : ℝ} {D : Set ℂ}

theorem exchange_place (v : Sweep.Site) : exchange (place v) = ![v 1,v 0,0] := by
  funext k
  fin_cases k <;> simp [place,exchange,Angle.axis,Equiv.swap_apply_def]

theorem mem_square (v : Sweep.Site) :
    exchange (place v) ∈ square h ↔ ∀ j, |v j| ≤ (h:ℤ) := by
  rw [exchange_place,square,Finset.mem_filter,Pressure.box_mem_iff]
  constructor
  · rintro ⟨hv,_⟩ j
    fin_cases j
    · exact abs_le.mpr (hv 1)
    exact abs_le.mpr (hv 0)
  intro hv
  refine ⟨fun j => ?_,rfl⟩
  fin_cases j
  · exact abs_le.mp (hv 1)
  · exact abs_le.mp (hv 0)
  simp

def address (x : Patch h) : Sweep.Site := ![x.val 1,x.val 0]

theorem exchange_address (x : Patch h) : exchange (place (address x)) = x.val := by
  rw [exchange_place]
  funext j
  fin_cases j
  · rfl
  · rfl
  exact (Finset.mem_filter.mp x.property).2.symm

theorem address_place (v : Sweep.Site) (hv : exchange (place v) ∈ square h) :
    address ⟨_,hv⟩ = v := by
  funext j
  fin_cases j <;> simp [address,exchange_place]

def shell (t : ℕ → ℝ) (D : Set ℂ) (i h : ℕ) : Mask h :=
  fun x => samplePoint t i (address x) ∉ D

theorem shell_inside {v : Sweep.Site} (hv : samplePoint t i v ∈ D)
    (hs : exchange (place v) ∈ square h) : ¬ shell t D i h ⟨_,hs⟩ := by
  unfold shell
  rw [address_place]
  exact not_not.mpr hv

theorem horizontal (v : Sweep.Site) :
    exchange (place v) ∈ square h ↔
      |(samplePoint t i v).re| ≤ Real.exp (-(t i)) * h ∧
      |(samplePoint t i v).im| ≤ Real.exp (-(t i)) * h := by
  rw [mem_square,samplePoint,Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,
    Sweep.embed_re,Sweep.embed_im,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
    mul_le_mul_iff_right₀ (Real.exp_pos _),mul_le_mul_iff_right₀ (Real.exp_pos _)]
  constructor
  · intro hv
    exact_mod_cast And.intro (hv 0) (hv 1)
  rintro ⟨h₁,h₂⟩ j
  fin_cases j
  · exact_mod_cast h₁
  exact_mod_cast h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale
end
