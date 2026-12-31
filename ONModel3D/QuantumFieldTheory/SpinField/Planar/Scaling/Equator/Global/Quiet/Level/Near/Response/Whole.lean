module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Response.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Field
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the uniform exponential bounds to the normalized
full spherical background. Rotation invariance identifies the
linear cost of an arbitrary positive test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response

open Critical Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Collision (Window State)
open Sphere (roundSample round_limit wholeLp whole_ae whole whole_laplace free exp_free)
open Sphere.Probe (valued valued_ae valued_mem window_limit smul_window mean partition mean_map
  partition_map window_exponential)
open MirrorCap.Mean (test_mean tilt_inner pressureSlope valued_smul)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ T : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

def tower (Δ T : ℝ) (n : ℕ) : RealTest := T • Sphere.round (3-Δ) n

theorem tower_window (Δ : ℝ) (hT : 0 ≤ T) (n : ℕ) : Window (tower Δ T n) := by
  refine smul_window hT ⟨Sphere.compact_roundCut _ _,fun x => ?_⟩
  rw [Sphere.round_apply]
  exact mul_nonneg (Sphere.weight_pos _ _).le (smoothTransition.nonneg _)

def slope (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (T : ℝ) (f : RealTest) := (∫ x, f x * Sphere.weight Δ x) * (deriv (free hu) T / (2*π^2))

include hr hΔ hz

theorem weighted_limit (hT : 0 ≤ T) {g : Field 2 → ℝ} (hg : MemLp g 2 Q.toMeasure) :
    Tendsto (fun n => ∫ w, g w * exp (Level.value c (tower Δ T n) w) ∂Q.toMeasure)
      atTop (𝓝 (∫ w, g w * exp (T * whole hu w) ∂Q.toMeasure)) := by
  have ht : Tendsto (fun n => valued hu (tower Δ T n)) atTop (𝓝 (T • wholeLp hu hz)) := by
    refine ((round_limit hu hz hΔ).const_smul T).congr fun n => ?_
    rw [tower,valued_smul]
    exact congrArg (T • ·) (Lp.ext ((Sphere.roundSample_ae hu n).trans (valued_ae hu _).symm))
  have he : ⇑(T • wholeLp hu hz : Lp ℝ 2 Q.toMeasure) =ᵐ[Q.toMeasure]
      fun w => T * whole hu w :=
    (Lp.coeFn_smul T _).trans ((whole_ae hu hz).fun_comp (T * ·))
  have hy (t : ℝ) : Integrable (fun w => exp (t*(T * whole hu w))) Q.toMeasure := by
    simp only [← mul_assoc]
    exact whole_laplace hu hr hΔ hz _
  exact window_limit hu hr (tower_window Δ hT) ht he hy hg

theorem partition_limit (hT : 0 ≤ T) :
    Tendsto (fun n => partition (Q.map fun w => c • w) (tower Δ T n)) atTop
      (𝓝 (exp (free hu T))) := by
  simp_rw [partition_map,exp_free hu hr hΔ hz]
  simpa only [one_mul,Level.value] using weighted_limit hu hr hΔ hz hT (memLp_const (1:ℝ))

theorem mean_limit (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hT : 0 ≤ T) {f : RealTest} (hf : Window f) :
    Tendsto (fun n => mean (Q.map fun w => c • w) (tower Δ T n) f) atTop
      (𝓝 (slope hu T f)) := by
  have hm := weighted_limit hu hr hΔ hz hT (valued_mem hu f)
  have he := test_mean hu hr hΔ hz hc hf T
  rw [tilt_inner] at he
  have hv : (∫ w, (c • w) (componentTest 0 f) * exp (T * whole hu w) ∂Q.toMeasure) =
      (∫ x, f x * Sphere.weight Δ x) * pressureSlope hu T := by
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [valued_ae hu f] with w hw using by rw [hw]
  rw [hv] at hm
  simp_rw [mean_map]
  have hs : (∫ x, f x * Sphere.weight Δ x) * pressureSlope hu T / exp (free hu T) = slope hu T f := by
    unfold pressureSlope slope
    field_simp
  rw [← hs]
  exact hm.div (partition_limit hu hr hΔ hz hT) (exp_pos _).ne'

omit hΔ hz in
include hu in
theorem exponential_mem {f : RealTest} (hf : Window f) (t : ℝ) :
    MemLp (fun w => exp (t * Level.value c f w)) 2 Q.toMeasure := by
  obtain ⟨u,he,_⟩ := window_exponential hu hr hf le_rfl t
  exact (Lp.memLp u).ae_eq (he.trans ((valued_ae hu f).fun_comp fun s => exp (t*s)))

variable {ν : State} {S : LatticeFamily} {p f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)

omit hr hΔ in
include hν hS hp hQ hd in
theorem laplace (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    (hT : 0 ≤ T) (hf : Window f) (t : ℝ) :
    let hu := (Sphere.calibrate hν hS hp hQ hd).2.1
    let c := (√(Rigid.line Q 1))⁻¹
    (∫ w, exp (t * Level.value c f w) ∂Q.toMeasure.tilted (fun w => T * whole hu w)) ≤
      exp (|t| * slope hu T f + (|t| * ‖valued hu f‖)^2) := by
  intro hu c
  have h := Sphere.calibrate hν hS hp hQ hd
  let M := Rigid.normalizedLaw Q
  have hn : Tendsto (fun n => partition M (tower Δ T n+t • f)) atTop
      (𝓝 (∫ w, exp ((fun w => T * whole hu w) w + t * Level.value c f w) ∂Q.toMeasure)) := by
    have hh := weighted_limit hu h.2.2 h.1 hz hT (exponential_mem hu h.2.2 hf t)
    simp only [← exp_add,add_comm (t * Level.value _ f _)] at hh
    refine hh.congr fun n => ?_
    rw [show M = Q.map fun w => c • w from rfl,partition_map]
    exact integral_congr_ae (.of_forall fun w => by
      change _ = exp (Sphere.Probe.field (tower Δ T n+t • f) (c • w))
      rw [Sphere.Probe.field_add,Sphere.Probe.field_smul]
      rfl)
  have hd' := partition_limit hu h.2.2 h.1 hz hT
  have hm := mean_limit hu h.2.2 h.1 hz hc hT hf
  have hg := hd'.mul (((hm.const_mul |t|).add_const ((|t| * ‖valued hu f‖)^2)).rexp)
  have hh := le_of_tendsto_of_tendsto' hn hg (fun n =>
    both_pressure hν hS hp hQ hd (tower_window Δ hT n) hf t)
  rw [integral_exp_tilted,← exp_free hu h.2.2 h.1 hz,div_le_iff₀' (exp_pos _)]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response
end
