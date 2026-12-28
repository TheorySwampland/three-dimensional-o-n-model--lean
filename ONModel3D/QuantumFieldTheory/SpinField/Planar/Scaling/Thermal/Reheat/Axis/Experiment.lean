module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dimension

/-! A common spectral experiment on the variable-temperature
family. At equality the propagating power and both strict margins
are consequences of the two physical comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (axialSpectrum axialReading Spectrum Density Moment
  Comparison initialMass exponent_bounds)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C r : ℝ} {ρ : Measure ℝ} {w : ℝ → ℝ}
    {q : FieldLaw 2 → ℝ → ℝ} {Z : FieldLaw 2 → ℝ}

structure Experiment (S : LatticeFamily) (ρ : Measure ℝ) (w : ℝ → ℝ)
    (q : FieldLaw 2 → ℝ → ℝ) (Z : FieldLaw 2 → ℝ) : Prop where
  moment : Moment ρ
  window : ∀ Y ∈ family S, Spectrum (axialSpectrum Y) w
  regular : ∀ Y ∈ family S, Density (logDensity w Y)
  initial : ContinuousOn (initialMass w) (family S)
  comparison : ∀ Y ∈ family S, Quiet q Z Y → Comparison ρ (axialSpectrum Y) w

variable (a : Experiment S ρ w q Z) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)

include a hS hg hη hc hC

theorem Experiment.continuous : ContinuousOn (axialReading ρ w) (family S) :=
  continuousOn_reading hS hg hη hc hC a.moment a.window a.regular a.initial

variable [SFinite ρ]

theorem Experiment.mono (hP : P ∈ family S) (hh : Quiet q Z P) (hr : 0 ≤ r) :
    axialReading ρ w P ≤ axialReading ρ w (action r P) := by
  rw [reading hS hg hη hc hC hP (a.window _ hP) (a.regular _ hP)]
  exact (a.comparison P hP hh).monotone a.moment (a.window _ hP) (a.regular _ hP) le_rfl hr

theorem Experiment.power (hP : P ∈ family S) (hh : Quiet q Z P) (hr : 0 < r)
    (he : axialReading ρ w (action r P) = axialReading ρ w P) :
    let Δ := (3 - axialReading ρ w P) / 2
    1/2 + η/2 ≤ Δ ∧ Δ ≤ 3/4 - η/2 ∧ axisDimension P = Δ ∧
      ∀ t > (0:ℝ), profile P t = t ^ (-2*Δ) := by
  let Δ := (3 - axialReading ρ w P) / 2
  rw [reading hS hg hη hc hC hP (a.window _ hP) (a.regular _ hP)] at he
  obtain ⟨_,_,_,hpow⟩ := (a.comparison P hP hh).two_point a.moment
    (a.window _ hP) (a.regular _ hP) (le_refl (0:ℝ)) hr he
  have hl := physical hS hg hη hc hC hP
  have hs := (hg.orbit hη hc hC hS hP).strict
  have h₁ : profile P 1 = 1 := by
    obtain ⟨_,_,_,h⟩ := hP
    exact h.profile_one hS hg hη hc
  have hp (t : ℝ) (ht : 0 < t) : profile P t = t ^ (-2*Δ) := by
    have he' := hpow t ht
    rw [hl.reads _ ht,hl.reads _ one_pos] at he'
    rw [component P ht,he',← mul_assoc,← component P one_pos,h₁,one_mul]
    rfl
  have hi := exponent_bounds hs (q := 2*Δ) fun t ht => by rw [hp t ht,h₁,one_mul,neg_mul]
  change 1/2 + η/2 ≤ Δ ∧ Δ ≤ 3/4 - η/2 ∧ axisDimension P = Δ ∧ _
  refine ⟨by linarith only [hi.1],by linarith only [hi.2],?_,hp⟩
  rw [axisDimension,hp _ (Real.exp_pos _),Real.log_rpow (Real.exp_pos _),Real.log_exp]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
