module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Response.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Strip.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Response

@[expose] public section
noncomputable section

/-! Rays in the spherical field. The uniform law is invariant
under angular translation, so the strip estimate applies at
every angle with the same constants. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

open Critical Critical.Interaction MeasureTheory Real Set Filter
open NonGaussian (betaChi)
open Collision (State)
open Sphere (whole free)
open Sphere.Probe (valued)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Rigid.Special.Axis.Margin (slabTime_nonneg slabTest slabTest_compact)
open Level.Near.Strip (Fits normCost normOrder massCost massOrder)
open Response (scaleFactor slope)
open Critical.Rotation (Plane)

variable {Q P : FieldLaw 2} {c Δ T A s σ : ℝ}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {ψ : Plane → ℝ}
    {Y : Lp ℝ 2 Q.toMeasure}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

include hz in
theorem preserved (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole hu w))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure) (θ : ℝ) :
    MeasurePreserving (tiltField θ) P.toMeasure P.toMeasure := by
  rw [hP]
  exact Tilt.preserved (ht θ) (measurable_const.mul (Sphere.Probe.measurable_whole hu hz))
    ((Polar.whole_tilt hu hz hΔ (ht θ)).fun_comp (T * ·))

def pressure (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (T : ℝ) :=
  |deriv (free hu) T / (2*π^2)|

include hu in
theorem norm_ray (hY : RayReading hm c ψ Y) (h : Fits (3-Δ) A s ψ)
    (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hA : 0 ≤ A) (hs : 0 < s) :
    ‖Y‖ ≤ A*s^(normOrder Δ)*normCost Δ := by
  obtain ⟨_,hr,_⟩ := id hY
  exact le_of_tendsto (hY.limit hu hr.smooth hr.compact).norm
    (.of_forall fun _ => h.slab_norm hΔ hA hs hu _ _ _)

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)

include hν hS hp hQ hd hz in
theorem tame_ray (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    (hP : P.toMeasure = Q.toMeasure.tilted
      (fun w => T * whole (Sphere.calibrate hν hS hp hQ hd).2.1 w))
    (hT : 0 ≤ T) (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hY : RayReading hm (√(Rigid.line Q 1))⁻¹ ψ Y) (h : Fits (3-Δ) A s ψ)
    (hA : 0 ≤ A) (hs : 0 < s) (hσ : 0 < σ)
    (h₁ : A*s^massOrder*massCost*pressure (Sphere.calibrate hν hS hp hQ hd).2.1 T ≤ σ)
    (h₂ : A*s^(normOrder Δ)*normCost Δ ≤ σ) :
    Tame P.toMeasure rate (σ*scaleFactor) Y := by
  obtain ⟨_,hr,_⟩ := id hY
  let u := (Sphere.calibrate hν hS hp hQ hd).2.1
  let f := fun n => slabTest n hr.smooth hr.compact
  have hf (n) : Collision.Window (f n) :=
    ⟨slabTest_compact _ _ _,fun _ => mul_nonneg (slabTime_nonneg _ _) (h.nonneg _)⟩
  have ht (n) : Tame P.toMeasure rate (σ*scaleFactor) (Level.reading u (f n)) := by
    rw [hP]
    refine Response.window hν hS hp hQ hd hz hc hT (hf n) hσ ?_
      ((h.slab_norm hΔ hA hs u hr.smooth hr.compact n).trans h₂)
    refine le_trans ?_ h₁
    refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (integral_nonneg
      (fun x => mul_nonneg ((hf n).2 x) (Sphere.weight_pos Δ x).le))) ?_
    exact mul_le_mul_of_nonneg_right
      (h.slab_mass (by linarith only [hΔ.1]) hA hs hr.smooth hr.compact n) (abs_nonneg _)
  obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hY.limit u hr.smooth hr.compact)).exists_seq_tendsto_ae
  rw [hP] at ht ⊢
  exact Tame.limit (fun n => ht (j n))
    ((Lp.aestronglyMeasurable Y).mono_ac (tilted_absolutelyContinuous _ _))
    ((tilted_absolutelyContinuous _ _).ae_le hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

/-! Tame estimates in a law absolutely continuous with respect
to the original law form a closed convex set in the original
square space. Thus angular averaging costs only the length of
the part of the arc on which the trace is nonzero. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

open Critical Filter MeasureTheory Real Set
open scoped Topology

variable {P Q : FieldLaw 2} {σ d : ℝ}

theorem closed (hac : P.toMeasure ≪ Q.toMeasure) (σ : ℝ) :
    IsClosed {x : Lp ℝ 2 Q.toMeasure | Tame P.toMeasure rate σ x} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨i,-,hi⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  exact Tame.limit (Z := fun n => z (i n)) (fun n => hz (i n))
    ((Lp.aestronglyMeasurable x).mono_ac hac) (hac.ae_le hi)

theorem convex (hac : P.toMeasure ≪ Q.toMeasure) (σ : ℝ) :
    Convex ℝ {x : Lp ℝ 2 Q.toMeasure | Tame P.toMeasure rate σ x} := by
  intro x hx y hy a b ha hb he
  have h := Tame.average (P := P.toMeasure) (σ := σ) (s := Finset.univ)
    (w := ![a,b]) (Z := ![⇑x,⇑y]) rate_pos
    (fun i _ => by fin_cases i; exact ha; exact hb)
    (by rw [Fin.sum_univ_two]; exact he)
    (fun i _ => by fin_cases i; exact hx; exact hy)
  refine h.congr (hac.ae_le ?_)
  filter_upwards [Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y]
    with w hw h₁ h₂
  rw [Fin.sum_univ_two,hw,Pi.add_apply,h₁,h₂]
  rfl

theorem average (hac : P.toMeasure ≪ Q.toMeasure) {F : ℝ → Lp ℝ 2 Q.toMeasure}
    (hc : Continuous F) (h : ∀ θ, Tame P.toMeasure rate σ (F θ))
    (hd : 0 < d) (hd' : d ≤ π) (hz : ∀ θ ∈ Icc d π, F θ = 0) :
    Tame P.toMeasure rate (d*σ) ⇑(∫ θ in 0..π, F θ) := by
  obtain ⟨y,hy,he⟩ := Dyson.integral_scale (convex hac σ) (closed hac σ) hc h 0 d
  have hh : (∫ θ in d..π, F θ) = ∫ _ in d..π, (0 : Lp ℝ 2 Q.toMeasure) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hd']
    exact hz
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 d)
    (hc.intervalIntegrable d π),hh,he,sub_zero,intervalIntegral.integral_zero,add_zero]
  change Tame P.toMeasure rate σ y at hy
  exact (hy.const_mul hd.ne').congr (hac.ae_le (Lp.coeFn_smul d y).symm)

theorem average_full (hac : P.toMeasure ≪ Q.toMeasure) {F : ℝ → Lp ℝ 2 Q.toMeasure}
    (hc : Continuous F) (h : ∀ θ, Tame P.toMeasure rate σ (F θ)) :
    Tame P.toMeasure rate (π*σ) ⇑(∫ θ in 0..π, F θ) := by
  obtain ⟨y,hy,he⟩ := Dyson.integral_scale (convex hac σ) (closed hac σ) hc h 0 π
  rw [he,sub_zero]
  change Tame P.toMeasure rate σ y at hy
  exact (hy.const_mul pi_ne_zero).congr (hac.ae_le (Lp.coeFn_smul π y).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band
end
