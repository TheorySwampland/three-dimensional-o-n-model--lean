module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Moment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sum of two opposite flux changes. The odd envelope controls
the nonlinear error on each side, while the smaller even envelope
controls the sum of the two linear responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux

open Critical Critical.Interaction Filter MeasureTheory Real Set NonGaussian
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Polar (doubled doubled_ae)
open Level.Near.Ward (Positive atField)
open Level.Near.Rim (Located halo)
open Sphere (whole half free)
open scoped Topology

variable {P Q : FieldLaw 2} {c Δ T A D s σ r L C : ℝ}
    {U V Z X Y : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

theorem formula (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hP : P.toMeasure = Q.toMeasure.tilted (⇑(doubled hz U)))
    (hU : Positive hu (doubled hz U)) (hX : Positive hu (doubled hz X))
    (Z : Lp ℝ 2 Q.toMeasure) (T : ℝ) :
    Interpolate.response P.toMeasure (shift P (doubled hz (X-U))) (shift P (T • Z : Lp ℝ 2 Q.toMeasure)) 1 =
      T * Band.flux Q X Z - atField (doubled hz U) (T • Z) := by
  have he : doubled hz U + (1:ℝ) • doubled hz (X-U) = doubled hz X := by
    rw [one_smul,double_sub,add_sub_cancel]
  rw [response hr hP hU (by rw [he]; exact hX),he,Ward.smul_right]
  have ht : Q.toMeasure.tilted (⇑(doubled hz X)) =
      Q.toMeasure.tilted (fun w => X (zeroMirror w) + X w) := by
    exact tilted_congr ((doubled_ae hz X).trans (.of_forall fun _ => add_comm _ _))
  rw [atField,ht]
  rfl

def loss (r L A D C σ : ℝ) :=
  2 * Interpolate.penalty (r*A*C) (unit*σ) r L +
    Interpolate.scale * (r*D*C*6 + Interpolate.error (unit*σ) r L) / r

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    {m : MomentFamily 2} (hm : RepresentsMoments Q m)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "base₀" => T • half (And.left (And.right (Sphere.calibrate hν hS hp hQ hd)))
local notation "g₀" => doubled hz (base₀)

def affordable (Δ T A s L : ℝ) : Prop :=
  0 < A ∧ 8*L*A ≤ T ∧ (8*L)^2 * (2*(size Δ A s*π)^2) < 1

include hc hm in
theorem pair (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w))
    (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hT : 0 < T) (hs : 0 < s)
    (hr : 1 ≤ r) (hL : r ≤ L)
    (hA : affordable Δ T A s L) (hD : affordable Δ T D s L)
    (hZ : Positive u₀ Z) (htrace : Dyson.sweep (tilt_preserving hν hS hp hQ) Z = half u₀)
    (hσ : 0 < σ) (ht : Tame P.toMeasure rate σ (T • Z : Lp ℝ 2 Q.toMeasure))
    (hy : DensityReads u₀ (future.indicator fun x => Sphere.weight (3-Δ) x * halo s x) V)
    (hmean : atField ((2:ℝ) • g₀) (doubled hz V) ≤ C) (hC : 0 ≤ C)
    (hx : Positive u₀ X) (hx' : Positive u₀ Y)
    (hl : Located u₀ A s (X-base₀)) (hl' : Located u₀ A s (Y-base₀))
    (he : Located u₀ D s ((X-base₀)+(Y-base₀))) :
    |(T * Band.flux Q X Z - atField g₀ (T • Z)) + (T * Band.flux Q Y Z - atField g₀ (T • Z))| ≤
      loss r L A D C σ := by
  have hh := Sphere.calibrate hν hS hp hQ hd
  have hP' := law_identity hz hP
  have h₀ := (Positive.upper hh.1 (Upper.spherical _ hT.le)
    (spherical_reads u₀ hh.1 hT.le)).double hz
  rw [← formula hz hh.2.2 hP' h₀ (hx.double hz),← formula hz hh.2.2 hP' h₀ (hx'.double hz)]
  have hr' := zero_lt_one.trans_le hr
  have hZ' := hZ.smul hT.le
  have ht' : Dyson.sweep (tilt_preserving hν hS hp hQ) (T • Z) = base₀ := by
    rw [Polar.sweep_smul,htrace]
  have hstep {B : ℝ} {W : Lp ℝ 2 Q.toMeasure} (hb : affordable Δ T B s L) (hw : Located u₀ B s W) :
      Interpolate.mixed P.toMeasure (shift P (doubled hz W)) (shift P (T • Z : Lp ℝ 2 Q.toMeasure))
        L (unit*σ) ∧ ∀ t ∈ Icc 0 r,
        |Interpolate.response P.toMeasure (shift P (doubled hz W))
          (shift P (T • Z : Lp ℝ 2 Q.toMeasure)) t| ≤ r*B*C := by
    have hfit := (mul_le_mul_of_nonneg_right (show r ≤ 8*L by linarith only [hr,hL]) hb.1.le).trans hb.2.1
    have hest := estimate hz hν hS hp hQ hd hc hm hP hT.le hΔ hb.1.le hs
    have hmoment := moment hν hS hp hQ hd hc hP hz (mirror hz hP) hT.le hb.1
      (hr.trans hL) hb.2.1 hest hb.2.2 hw
    exact ⟨mixed hσ ht hmoment,fun _ => along hz hν hS hp hQ hd hP' hZ' ht' hy hmean hC
      hb.1.le hs hfit hw⟩
  obtain ⟨h₁,h₂⟩ := hstep hA hl
  obtain ⟨h₃,h₄⟩ := hstep hA hl'
  obtain ⟨h₅,h₆⟩ := hstep hD he
  have hi (W : Lp ℝ 2 Q.toMeasure) : Integrable (⇑W) P.toMeasure := by
    rw [hP']
    exact h₀.integrable hh.2.2 _
  have hc' : P.toMeasure ≪ Q.toMeasure := hP' ▸ tilted_absolutelyContinuous _ _
  refine Interpolate.pair h₁ h₃ h₅ ?_ (mul_pos unit_pos hσ) hr hL
    (mul_nonneg (mul_nonneg hr'.le hA.1.le) hC) (mul_nonneg (mul_nonneg hr'.le hD.1.le) hC)
    (centered (hi _)) h₂ h₄ h₆
  rw [double_add]
  exact shift_add (hi _) (hi _) (hc'.ae_le (Lp.coeFn_add _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux
end
