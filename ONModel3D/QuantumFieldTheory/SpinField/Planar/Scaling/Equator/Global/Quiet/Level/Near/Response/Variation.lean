module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Response.Whole
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centered exponential of a signed compact change is bounded
by its two vacuum energies. Only the negative part must fit under
the background, which eventually agrees with its radial cutoff
throughout the support of that part. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response

open Critical Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Collision (Window State)
open Sphere (whole whole_laplace free exp_free)
open Sphere.Probe (valued valued_ae valued_mem mean partition partition_map field_add partition_pos)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ T : ℝ} {f g : RealTest}

theorem fit (hT : 0 ≤ T) (hg : Window g) (hu : ∀ x, g x ≤ T * Sphere.weight (3-Δ) x) :
    ∀ᶠ n in atTop, ∀ x, g x ≤ tower Δ T n x := by
  obtain ⟨B,hB⟩ := hg.1.isCompact.exists_bound_of_continuousOn
    Sphere.smooth_radius.continuous.continuousOn
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with n hn
  intro x
  by_cases hx : x ∈ tsupport ⇑g
  · have hh : radius x ^ 2 ≤ (n:ℝ) := ((le_abs_self _).trans (hB x hx)).trans hn
    change g x ≤ T * Sphere.round (3-Δ) n x
    rw [Sphere.round_apply,smoothTransition.one_of_one_le (by linarith only [hh]),mul_one]
    exact hu _
  rw [image_eq_zero_of_notMem_tsupport hx]
  exact (tower_window _ hT n).2 x

variable (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

include hu hr in
theorem signed_mem (hf : Window f) (hg : Window g) :
    MemLp (fun w => exp (Level.value c f w - Level.value c g w)) 2 Q.toMeasure := by
  have hm : Measurable (fun w => Level.value c f w - Level.value c g w) := (Level.value_measurable c f).sub (Level.value_measurable c g)
  rw [memLp_two_iff_integrable_sq hm.exp.aestronglyMeasurable]
  refine ((exponential_mem hu hr hf 2).integrable_mul (exponential_mem hu hr hg (-2))).congr
    (.of_forall fun w => ?_)
  dsimp only [Pi.mul_apply]
  rw [sq,← exp_add,← exp_add]
  congr 1
  ring

include hr hΔ hz in
theorem average (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (T : ℝ) (hf : Window f) :
    let μ := Q.toMeasure.tilted (fun w => T * whole hu w)
    Integrable (Level.value c f) μ ∧ (∫ w, Level.value c f w ∂μ) = slope hu T f := by
  intro μ
  have hi := whole_laplace hu hr hΔ hz T
  constructor
  · unfold μ
    rw [integrable_tilted_iff hi]
    exact (Sphere.Probe.whole_square hu hr hΔ hz T).integrable_mul (valued_mem hu f)
  have hh := MirrorCap.Mean.test_mean hu hr hΔ hz hc hf T
  rw [MirrorCap.Mean.tilt_inner] at hh
  have hv : (∫ w, Level.value c f w * exp (T * whole hu w) ∂Q.toMeasure) =
      (∫ x, f x * Sphere.weight Δ x) * MirrorCap.Mean.pressureSlope hu T := by
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards [valued_ae hu f] with w hw using by rw [hw]; rfl
  unfold μ
  rw [integral_tilted,← exp_free hu hr hΔ hz]
  refine Eq.trans (b := (∫ w, Level.value c f w * exp (T * whole hu w) ∂Q.toMeasure) /
    exp (free hu T)) ?_ ?_
  · rw [← integral_div]
    exact integral_congr_ae (.of_forall fun w => by dsimp only; rw [smul_eq_mul]; ring)
  rw [hv,MirrorCap.Mean.pressureSlope,slope]
  field_simp

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)

include hz hν hS hp hQ hd in
theorem variation (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    (hT : 0 ≤ T) (hf : Window f) (hg : Window g)
    (hfit : ∀ x, g x ≤ T * Sphere.weight (3-Δ) x) :
    let u := (Sphere.calibrate hν hS hp hQ hd).2.1
    let d := (√(Rigid.line Q 1))⁻¹
    let F := fun w => T * whole u w
    let X := fun w => Level.value d f w - Level.value d g w
    (∫ w, exp (X w) ∂Q.toMeasure.tilted F) ≤
      exp (slope u T f - slope u T g + (‖valued u f‖^2 + ‖valued u g‖^2)) := by
  intro u d F X
  have h := Sphere.calibrate hν hS hp hQ hd
  let M := Rigid.normalizedLaw Q
  have hn : Tendsto (fun n => partition M (tower Δ T n-g+f)) atTop
      (𝓝 (∫ w, exp (F w + X w) ∂Q.toMeasure)) := by
    have hh := weighted_limit u h.2.2 h.1 hz hT (signed_mem u h.2.2 hf hg)
    simp only [← exp_add,add_comm (Level.value _ f _ - Level.value _ g _)] at hh
    refine hh.congr fun n => ?_
    rw [show M = Q.map fun w => d • w from rfl,partition_map]
    refine integral_congr_ae (.of_forall fun w => ?_)
    change exp (Sphere.Probe.field (tower Δ T n) (d • w) +
      (Sphere.Probe.field f (d • w) - Sphere.Probe.field g (d • w))) =
      exp (Sphere.Probe.field (tower Δ T n-g+f) (d • w))
    rw [field_add]
    unfold Sphere.Probe.field componentTest
    rw [map_sub,map_sub]
    congr 1
    ring
  have hm := (mean_limit u h.2.2 h.1 hz hc hT hf).sub (mean_limit u h.2.2 h.1 hz hc hT hg)
  have ht := (partition_limit u h.2.2 h.1 hz hT).mul
    ((hm.add_const (‖valued u f‖^2 + ‖valued u g‖^2)).rexp)
  rw [integral_exp_tilted]
  have hF : (∫ w, exp (F w) ∂Q.toMeasure) = exp (free u T) := (exp_free u h.2.2 h.1 hz T).symm
  rw [hF,div_le_iff₀' (exp_pos _)]
  refine le_of_tendsto_of_tendsto hn ht ?_
  filter_upwards [fit hT hg hfit] with n hng
  have h₁ := partition_pos h.2.2 (Sphere.Probe.sum_window
    (Sphere.Probe.diff_window hg (tower_window _ hT n) hng) hf)
  have h₂ := partition_pos h.2.2 (tower_window Δ hT n)
  have h₃ := signed hν hS hp hQ hd (tower_window _ hT n) hf hg hng
  rw [sub_le_iff_le_add,add_comm _ (log _)] at h₃
  have h₄ := exp_le_exp.mpr h₃
  rw [exp_log h₁,exp_add,exp_log h₂] at h₄
  exact h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response
end
