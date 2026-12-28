module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Reflection

/-! Strict upper bound on the first nonvacuum scalar singlet from
four-point crossing. Each interval uses its own integer functional.
The result uses no information about a lattice thermal observable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open MeasureTheory

/-- The five separating functionals, including the infinite spin and
energy tails and both endpoints of each magnetic dimension interval. -/
theorem valid (i : Fin 5) : Valid (data i) (upper i) (cut i) :=
  valid_of_polynomial i (polynomial_eq i)

namespace Spectrum

variable {ν : Spectrum} {Δ e : ℝ}

/-- All five bounds apply to the scalar part of the two-leg spectral
measure, even when the spectrum is continuous. -/
theorem Crosses.band (h : Crosses ν Δ) (hs : Supported ν) (i : Fin 5)
    (hl : 1 / 2 ≤ Δ) (hu : Δ ≤ (upper i : ℝ) / 20) :
    0 < ν .singlet {x | x.2 = 0 ∧ x.1 < (cut i : ℝ) / 20} :=
  h.scalar_mass hs (valid i) hl hu

/-- A lower bound for the full nonvacuum singlet spectrum is in
particular a lower bound on the singlet part of the two-leg measure.
Here only its spin-zero component is needed. -/
theorem Crosses.strict_upper (h : Crosses ν Δ) (hs : Supported ν)
    (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4)
    (he : ∀ᵐ x ∂ν .singlet, x.2 = 0 → e ≤ x.1) :
    e < min (4 * Δ) (11 / 4) := by
  obtain ⟨i, hi, hd⟩ := select hl hu
  exact (h.lt_cut hs (valid i) hl.le hi he).trans_le hd

/-- The first interval gives the stronger strict bound of two. -/
theorem Reflects.lt_two (h : Reflects ν Δ) (hs : Supported ν) (hr : Room ν)
    (hl : 1 / 2 ≤ Δ) (hu : Δ ≤ 11 / 20)
    (he : ∀ᵐ x ∂ν .singlet, x.2 = 0 → e ≤ x.1) : e < 2 := by
  have h₀ : Δ ≤ (upper 0 : ℝ) / 20 := by norm_num [upper]; exact hu
  have hcut : (cut 0 : ℝ) / 20 = 2 := by norm_num [cut]
  exact ((h.crosses hs hr).lt_cut hs (valid 0) hl h₀ he).trans_eq hcut

/-- The subthreshold band has positive mass in the real dipole.
The lower endpoint one follows from the nonvacuum support condition. -/
theorem Reflects.scalar_band (h : Reflects ν Δ) (hs : Supported ν) (hr : Room ν)
    (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4) :
    0 < ν .singlet {x | x.2 = 0 ∧ 1 ≤ x.1 ∧ x.1 < min (4 * Δ) (11 / 4)} := by
  obtain ⟨i, hi, hd⟩ := select hl hu
  refine lt_of_lt_of_le ((h.crosses hs hr).band hs i hl.le hi) (measure_mono_ae ?_)
  filter_upwards [hs .singlet] with x hx hx'
  refine ⟨hx'.1, ?_, hx'.2.trans_le hd⟩
  simpa only [hx'.1, Nat.cast_zero, zero_add] using hx.2

/-- The T41 upper bound from undifferentiated crossing in the split
coordinates and convergence at a slightly larger radial parameter. -/
theorem Reflects.strict_upper (h : Reflects ν Δ) (hs : Supported ν) (hr : Room ν)
    (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4)
    (he : ∀ᵐ x ∂ν .singlet, e ≤ x.1) :
    e < min (4 * Δ) (11 / 4) :=
  (h.crosses hs hr).strict_upper hs hl hu (he.mono fun _ hx _ => hx)

end Spectrum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
