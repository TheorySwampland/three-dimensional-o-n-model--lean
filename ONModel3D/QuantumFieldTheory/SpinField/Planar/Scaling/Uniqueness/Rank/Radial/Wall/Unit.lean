module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The Kelvin pairing of the calibrated pulse has limit one for
arbitrary simultaneous dyadic contractions. Its physical exterior
prediction therefore converges strongly to a unit vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Thermal
open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Infrared.Correlation (one Active block)
open NonGaussian.Pairing (integrableWords_of_limit)

private theorem cancel {e F C : ℝ} (hF : 0 < F) (hC : 0 < C) :
    ((2:ℝ)^e)^4 * (((1/2:ℝ)^e * F^2 / C) * ((1/2:ℝ)^e * F^2 / C) *
      (C * C / ((2:ℝ)^e)^2 / F^4)) = 1 := by
  have ht := Real.rpow_pos_of_pos zero_lt_two e
  rw [one_div,Real.inv_rpow zero_le_two]
  field_simp

theorem good_block {X : Pulse} (h : (pulse X).good) :
    ∀ i, UniqueCFT.Kelvin.Good (block X.pair i) := by
  intro i
  fin_cases i
  · exact h ((0,0) : Fin 2 × Fin 2)
  exact h ((0,1) : Fin 2 × Fin 2)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hg : Dose.Leg.Geometry (normalizedKernel Q) (dimension f Q))

include hν hS hf hw h

theorem unit_response {H : Infrared.Dipole} (ha : Active H)
    (hs : (Outer.calibratedPulse Q hg (candidate f Q) H).supported b)
    (hb : 0 < b) (hb' : b < 1/8) :
    let e := candidate f Q
    let X := Outer.calibratedPulse Q hg e H
    Tendsto (fun k => ((2:ℝ)^e)^4 * (X.gain * X.gain *
      (one Q (dimension f Q) (inverted (dimension f Q) H) H k / Thermal.Reheat.Reconstruction.Moment.weight e k)))
      atTop (𝓝 1) := by
  intro e X
  have hg' := interior_good (pulse_supported hs ha.admissible hb hb').1
  have hh : ∀ i, UniqueCFT.Kelvin.Good (block H i) := good_block hg'
  have hl := Outer.physical hν hS hf hw h hg
    (windows (X := X) ha hs hb hb' (dimension f Q))
  change Tendsto (fun k => one Q (dimension f Q) (inverted (dimension f Q) H) H k /
    Thermal.Reheat.Reconstruction.Moment.weight e k) atTop (𝓝 (Outer.exterior hg e (inverted (dimension f Q) H) *
      Outer.strength hg e H / ((2:ℝ)^e)^2 / Bond.Stationary.factor Q ^ 4)) at hl
  rw [exterior_eq hg e hh] at hl
  obtain ⟨_,ht⟩ := Outer.level hν hS hf hw h hg
  obtain ⟨_,hc⟩ := Growth.of_twist hν Current.bounded_twist
  have hF := Bond.Stationary.factor_pos (hc.unit hν hS hf h.cluster)
  have hC := Outer.strength_pos ht ha
  have hlim := (hl.const_mul (X.gain * X.gain)).const_mul (((2:ℝ)^e)^4)
  have hnorm : ((2:ℝ)^e)^4 * (X.gain * X.gain *
      (Outer.strength hg e H * Outer.strength hg e H / ((2:ℝ)^e)^2 /
      Bond.Stationary.factor Q ^ 4)) = 1 := cancel hF hC
  rw [hnorm] at hlim
  exact hlim

theorem unit_limit {H : Infrared.Dipole} (ha : Active H)
    (hs : (Outer.calibratedPulse Q hg (candidate f Q) H).supported b)
    (hb : 0 < b) (hb' : b < 1/8) :
    let e := candidate f Q
    let X := Outer.calibratedPulse Q hg e H
    ∃ v : Magnetic Q, Tendsto (fun m => Outer.predict (1/4)
      ((X.chain (dimension f Q) e m).value (integrableWords_of_limit h.limit)))
      atTop (𝓝 v) ∧ ‖v‖ = 1 := by
  intro e X
  have hc := conformal hν hS hf hw h.cluster
  have hp : Planar.Recovery.Layer.Match.Sphere.Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf h.cluster hc
  have hsc := (hw.primary hν hS hf h.cluster).2.1
  refine strong (unit_response hν hS hf hw h hg ha hs hb hb') ?_
  intro m n k hk
  exact dyadic hν hS hf h hsc hp hc hs ha.admissible hb hb' rfl
    (integrableWords_of_limit h.limit) e hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
