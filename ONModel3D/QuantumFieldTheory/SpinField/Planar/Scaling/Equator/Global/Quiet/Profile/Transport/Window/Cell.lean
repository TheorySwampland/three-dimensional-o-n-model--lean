module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Window.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sensor.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both the original cell weights and the smoothed weights
are carried by a common set of lattice sites. No assumption
of positivity on the smoothing kernel is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Observation.Estimate.Discrete.Common
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology ContDiff

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}

open Smoothing (sampled)

structure Smearing (n : ℕ) (h : ℝ) : Prop where
  room : Room n
  mesh_le : (mesh n).val ≤ h
  small : h ≤ 1/131072

def Near (f : RealTest) := ∀ y ∈ tsupport ⇑f, ‖y‖ ≤ 1/16384

theorem Near.axis (hf : Near f) (i : Fin 3) : Near (axisDerivative i f) :=
  fun y hy => hf y (tsupport_axisDerivative_subset i f hy)

theorem Smearing.pos (hs : Smearing n h) : 0 < h :=
  (mesh n).property.trans_le hs.mesh_le

theorem Smearing.zero (hs : Smearing n h) (hf : HasCompactSupport ⇑f) (hn : Near f)
    {g : ℝ} (hg : |g| ≤ h) {a : Site} (ha : a ∉ box (3*tiny n)) :
    sampled (mesh n) f hf g (Stress.position (mesh n) a) = 0 := by
  simp only [sampled,Cell.probe_apply,Cell.average,Smoothing.test_apply,Smoothing.convolve]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem Cell.compact_cube.measurableSet] with t ht
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_contra he
  let p := Stress.position (mesh n) a
  let x := p + (mesh n).val • t - g • y
  have hx : x ∈ tsupport ⇑f := subset_tsupport _ (right_ne_zero_of_mul he)
  have hy := Smoothing.kernel_support (subset_tsupport _ (left_ne_zero_of_mul he))
  rw [Metric.mem_closedBall,dist_zero_right] at hy
  have hw := Cell.displacement ht (mesh n).val
  rw [abs_of_pos (mesh n).property] at hw
  apply ha
  apply hs.room.inside hs.small (hn x hx)
  rw [Support.mem_patch]
  have hs' : ‖g • y‖ ≤ h*7 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hg hy (norm_nonneg _) hs.pos.le
  change ‖p-x‖ ≤ _
  rw [show p-x = g • y - (mesh n).val • t by unfold x; abel]
  exact (norm_sub_le ..).trans (by linarith only [hw,hs.mesh_le,hs'])

def probeSum (z : Spacing → Spacing) (n : ℕ) (d : Fin 2) (w : Site → ℝ) : Observable :=
  (mesh n).val^3 • ∑ a ∈ box (3*tiny n), (w a * (z (mesh n)).val) • shift a (spin d)

theorem Smearing.sum (hs : Smearing n h) (hf : HasCompactSupport ⇑f) (hn : Near f)
    {g : ℝ} (hg : |g| ≤ h) (z : Spacing → Spacing) (d : Fin 2) :
    smoothed z n d f hf g = probeSum z n d
      (fun a => sampled (mesh n) f hf g (Stress.position (mesh n) a)) := by
  funext σ
  let b := mesh n
  change (∑' a : Site, b.val^3 * (sampled b f hf g (Stress.position b a) *
    ((z b).val * (color d σ a).val 0))) = _
  rw [tsum_eq_sum (s := box (3*tiny n)),probeSum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have he : shift a (spin d) σ = (σ a).val d := by
      change (σ (a+0)).val d = _
      rw [add_zero]
    rw [color_zero,Pi.smul_apply,smul_eq_mul,he]
    unfold b
    ring
  intro a ha
  unfold b
  rw [hs.zero hf hn hg ha,zero_mul,mul_zero]

theorem probeSum_bounded (z : Spacing → Spacing) (n : ℕ) (d : Fin 2) (w : Site → ℝ) :
    IsBoundedObservable (probeSum z n d w) :=
  (IsBoundedObservable.finsetSum _ (fun a =>
    ((coordinate_bounded 0 d).translate a).smul (w a * (z (mesh n)).val)) _).smul _

theorem probeSum_support (hr : Room n) (z : Spacing → Spacing) (d : Fin 2) (w : Site → ℝ) :
    DependsOn (probeSum z n d w) (box (inner n) : Set Site) := by
  intro σ τ e
  simp only [probeSum,Pi.smul_apply,Finset.sum_apply,spin,QFTInfra.LatticeMaximalCorrelation.shift,
    Function.comp_apply,QFTInfra.LatticeMaximalCorrelation.translate]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun a ha => ?_)
  have he : σ (a+0) = τ (a+0) :=
    e _ (by rw [add_zero]; exact Cut.box_subset (show 3*tiny n ≤ inner n by have := hr.fits; omega) ha)
  exact congrArg (fun p : Spin 2 => (w a * (z (mesh n)).val) • p.val d) he

theorem Smearing.localize (hs : Smearing n h) (hf : HasCompactSupport ⇑f) (hn : Near f)
    {g : ℝ} (hg : |g| ≤ h) (z : Spacing → Spacing) (d : Fin 2) :
    IsBoundedObservable (smoothed z n d f hf g) ∧
      DependsOn (smoothed z n d f hf g) (box (inner n) : Set Site) := by
  rw [hs.sum hf hn hg]
  exact ⟨probeSum_bounded ..,probeSum_support hs.room ..⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
