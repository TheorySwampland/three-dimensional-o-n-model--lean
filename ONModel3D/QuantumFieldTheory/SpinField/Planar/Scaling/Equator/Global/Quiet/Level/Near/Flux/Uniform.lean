module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Band.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unperturbed trace and the mean of the smooth circular
majorant are controlled by the same ray estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux

open Critical Critical.Interaction Filter MeasureTheory Set Real NonGaussian
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_twice)
open Polar (doubled doubled_ae)
open Level.Near.Ward (Positive atField)
open Level.Near.Strip (normCost normOrder massCost massOrder)
open Sphere (whole half free)
open scoped Topology InnerProductSpace

variable {P Q : FieldLaw 2} {c Δ T A s σ δ : ℝ}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {V Z : Lp ℝ 2 Q.toMeasure} {Y : ℕ → Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

def size (Δ A s : ℝ) := A*s^(normOrder Δ)*normCost Δ

def width (Δ A s p : ℝ) :=
  (A*s^massOrder*massCost*p + size Δ A s + s^3) * Response.scaleFactor

theorem width_pos (Δ : ℝ) (hA : 0 ≤ A) (hs : 0 < s) {p : ℝ} (hp : 0 ≤ p) :
    0 < width Δ A s p := by
  have h₁ := Strip.massCost_nonneg
  have h₂ := Strip.normCost_nonneg Δ
  exact mul_pos (by unfold size; positivity) Response.scale_pos

def sphericalLaw (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (T : ℝ) : FieldLaw 2 :=
  ⟨Q.toMeasure.tilted (fun w => T*whole hu w),
    isProbabilityMeasure_tilted (Sphere.whole_laplace hu hr hΔ hz T)⟩

include hz in
theorem mirror (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T*whole hu w)) :
    MeasurePreserving zeroMirror P.toMeasure P.toMeasure := by
  rw [hP]
  refine Tilt.preserved hz (measurable_const.mul (Sphere.Probe.measurable_whole hu hz)) ?_
  exact .of_forall fun w => by simp only [Function.comp_apply,whole,zeroMirror_twice,add_comm]

theorem law_identity (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T*whole hu w)) :
    P.toMeasure = Q.toMeasure.tilted (⇑(doubled hz (T • half hu))) :=
  hP.trans (tilted_congr (whole_form hz hu T).symm)

theorem ray (h : Band.Estimate P hm c Δ 1 1 σ δ)
    (hT : 0 < T)
    (hY : ∀ n, RayReading hm c (leaf n (Sphere.test (3-Δ) n) (π/2)) (Y n))
    (hl : Tendsto Y atTop (𝓝 Z)) (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) :
    Tame P.toMeasure rate (T*σ) (T • Z : Lp ℝ 2 Q.toMeasure) ∧ Positive hu Z := by
  have hh : Band.Confined 1 (Sphere.weight (3-Δ)) := by
    intro _ p _ _
    rw [one_mul,Strip.den]
    have hh : |p 1| ≤ ‖p‖ := PiLp.norm_apply_le p 1
    linarith only [hh,sq_nonneg (‖p‖-2)]
  have ht : Tame P.toMeasure rate σ Z := by
    refine (Band.closed h.ac _).mem_of_tendsto hl (.of_forall fun n => ?_)
    have hf := hh.fits (Hemisphere.upper _) n (π/2)
    rw [← Hemisphere.test_eq] at hf
    exact (h.ray (hY n) hf).1
  have hp : Positive hu Z := by
    refine (Positive.closed hu).mem_of_tendsto hl (.of_forall fun n => ?_)
    exact Positive.ray hu (hY n) (leaf_nonneg (Sphere.valid _ _).2 _ _)
  exact ⟨(ht.const_mul hT.ne').congr (h.ac.ae_le (Lp.coeFn_smul T Z).symm),hp⟩

theorem baseline (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    (hs : Dyson.sweep ht Z = half hu) (T : ℝ) :
    2*π * atField (doubled hz (T • half hu)) (T • Z) = T * deriv (free hu) T := by
  let D := (Sphere.Probe.whole_square hu hr hΔ hz T).toLp _
  have he := (Sphere.Probe.whole_square hu hr hΔ hz T).coeFn_toLp
  have hd := Polar.charge_deriv hu hr hΔ hz hs T
    (D := D) (he.trans ((whole_form hz hu T).symm.fun_comp exp))
  have hh : atField (doubled hz (T • half hu)) Z = ⟪Z,D⟫_ℝ / exp (free hu T) := by
    rw [Ward.ratio,L2.inner_def,Sphere.exp_free hu hr hΔ hz]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [he,whole_form hz hu T] with w hw hw'
      rw [Real.inner_apply,hw']
      rw [show D w = _ from hw]
    exact integral_congr_ae ((whole_form hz hu T).fun_comp exp)
  rw [Ward.smul_right,hh,hd]
  ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "c₀" => (√(Rigid.line Q 1))⁻¹

include hz hc in
theorem estimate (hm : RepresentsMoments Q m)
    (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w))
    (hT : 0 ≤ T) (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hA : 0 ≤ A) (hs : 0 < s) :
    Band.Estimate P hm c₀ Δ A s (width Δ A s (Band.pressure u₀ T)) (size Δ A s) := by
  have h₁ : 0 ≤ A*s^massOrder*massCost*Band.pressure u₀ T :=
    mul_nonneg (mul_nonneg (by positivity) Strip.massCost_nonneg) (abs_nonneg _)
  have h₂ : 0 ≤ size Δ A s := mul_nonneg (by positivity) (Strip.normCost_nonneg _)
  have h₃ : 0 ≤ s^3 := by positivity
  unfold width
  exact Band.estimate hν hS hp hQ hd hz hc hm hP hT hΔ hA hs (by positivity)
    (by linarith only [h₂,h₃]) (by unfold size; linarith only [h₁,h₃])

include hz hc in
theorem halo_mean (hm : RepresentsMoments Q m)
    (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hT : 0 < T) (hs : 0 < s)
    (hv : DensityReads u₀ (future.indicator fun x => Sphere.weight (3-Δ) x * Rim.halo s x) V) :
    atField ((2:ℝ) • doubled hz (T • half u₀)) (doubled hz V) ≤
      unit * (2*(π*width Δ 1 (2*s) (Band.pressure u₀ (2*T)))) := by
  have h := Sphere.calibrate hν hS hp hQ hd
  let P := Flux.sphericalLaw u₀ h.2.2 h.1 hz (2*T)
  have hP : P.toMeasure = Q.toMeasure.tilted (fun w => (2*T)*whole u₀ w) := rfl
  have he := estimate hz hν hS hp hQ hd hc hm hP (by positivity) hΔ zero_le_one
    (mul_pos zero_lt_two hs)
  have ht := (he.full hν hS hp hQ (prepare_dimension hν hS hp hQ hd) zero_lt_one
    ((Rim.round s).upper _) (Rim.halo_confined hs _) hv).1
  have hh := (ht.add rate_pos (ht.comp (mirror hz hP))).congr
    (he.ac.ae_le (doubled_ae hz V).symm)
  have hl := law_identity hz hP
  rw [mul_smul,Polar.doubled_smul hz 2] at hl
  rw [atField,← hl]
  exact mean_le (mul_pos zero_lt_two (mul_pos pi_pos (width_pos _ zero_le_one
    (by positivity) (abs_nonneg _)))) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux
end
