module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Use the same small centered pair for each translated magnetic reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {e : ℝ} {H : Infrared.Dipole}
open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Bond.Stationary (spinLaw)
open Infrared Infrared.Correlation

open Reheat.Reconstruction hiding value inverted
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Uniqueness.Realizes ν S f u Q)
    (hg : Dose.Leg.Geometry (normalizedKernel Q) (dimension f Q))
include hν hS hf hw h hg

theorem stationary (ha : Active H) (hh : H.Inside) (ho : H.1 0 = 0 ∧ H.2 0 = 0) (m : ℕ) :
    let Δ := dimension f Q
    let e := candidate f Q
    let X := calibratedPulse Q hg e H
    let P := X.chain Δ e
    let hQ := integrableWords_of_limit h.limit
    let hi := invariant hν hS h.limit.1
    let Y := magnify Δ e (P m)
    Tendsto (fun n => ⟪(P m).value hQ,motion hi ((P n).value hQ)⟫_ℝ) atTop
      (𝓝 (X.gain * Y.gain * (exterior hg e Y.pair * strength hg e H /
        ((2:ℝ)^e)^2 / Bond.Stationary.factor Q^4))) := by
  intro Δ e X P hQ hi Y
  have hs := (hw.primary hν hS hf h.cluster).2.1
  have hp := physical hν hS hf hw h hg (windows_far (X := X) ha hh ho Δ e m)
  apply (tendsto_add_atTop_iff_nat 4).mp
  refine (hp.const_mul (X.gain * Y.gain)).congr fun n => ?_
  rw [positioned hs hi X (P m) e n,chain_pair hs hQ X Y rfl]

omit hν hS hf hw h hg in
private theorem compatible {x b g c w : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hx : x = ((1/2:ℝ)^e * b^2 / c))
    (hy : c = g*w) :
    x * (x * g * w) * c / ((2:ℝ)^e)^2 / b^4 = ((1/2:ℝ)^e)^4 := by
  have hp := Real.rpow_pos_of_pos zero_lt_two e
  rw [mul_assoc x g w,← hy,hx,show (1/2:ℝ)^e = ((2:ℝ)^e)⁻¹ by rw [one_div,Real.inv_rpow zero_le_two]]
  field_simp

theorem iterated (ha : Active H) (hh : H.Inside) (ho : H.1 0 = 0 ∧ H.2 0 = 0) :
    let Δ := dimension f Q
    let e := candidate f Q
    let X := calibratedPulse Q hg e H
    signal (X.chain Δ e) (integrableWords_of_limit h.limit)
      (invariant hν hS h.limit.1) ((1/2:ℝ)^e) := by
  intro Δ e X
  obtain ⟨_,hl⟩ := level hν hS hf hw h hg
  obtain ⟨_,hh'⟩ := Growth.of_twist hν Current.bounded_twist
  have hp := Bond.Stationary.factor_pos (hh'.unit hν hS hf h.cluster)
  have hc := strength_pos hl ha
  have ht := ((shifted_integral (Δ := Δ) ha hh hl.pos).const_mul
    (X.gain * ‖Channel.ground hg e‖)).const_mul X.gain
  have hh₁ := ((ht.mul_const (strength hg e H)).div_const (((2:ℝ)^e)^2)).div_const
    (Bond.Stationary.factor Q^4)
  have hnorm : X.gain * (X.gain * ‖Channel.ground hg e‖ * (∫ u, weight Δ e H u)) *
      strength hg e H / ((2:ℝ)^e)^2 / Bond.Stationary.factor Q^4 = ((1/2:ℝ)^e)^4 :=
    compatible hp hc rfl rfl
  rw [hnorm] at hh₁
  refine hh₁.congr fun m => ?_
  rw [(stationary hν hS hf hw h hg ha hh ho m).limUnder_eq]
  have he := transported (Δ := Δ) (e := e) (hg := hg) X (Pulse.mesh m)
  dsimp only at he
  rw [show X.pair = H from rfl] at he
  rw [← he,← mul_div_assoc,← mul_div_assoc]
  simp only [mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
