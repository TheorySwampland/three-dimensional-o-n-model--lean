module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Moving
import Mathlib.Tactic.Linarith

/-! Read the two compact integrals along the physical filter.
The test radius and the logarithmic length are fixed throughout
this passage, while the magnetic separation still moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Mixed (Symbol Table)
open Cloud (time to_integer)
open Stress.Fixed.Construction.Response (mesh)
open Peak.Wall (terminal)
open Equator.Quiet.Profile (amp amp_pos level width bump)
open Frame (traceWord)
open Selection.Observation.Estimate.Single (spin)

variable {F : ℕ → Frame} {a : ℕ → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {u : Ultrafilter ℕ} {v : ℕ → ℝ} {s b h R : ℝ}

open Source.Lattice (siteAt Varying)
open Equator.Quiet.Profile.Insertion (cut_smooth cut_one cut_zero)
open Equator.Quiet.Profile (bump_smooth bump_support)
variable (A : Table u ν (time F) (reading F a))
    (hF : ∀ i, (F i).ν = ν) (ht : Tendsto (time F) u atTop)
    (hν : IsFreeBoundaryState betaChi ν)
    (hu : (u : Filter ℕ) ≤ atTop)

def average {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X) (R h s : ℝ) := (∫ b, bump b * localValue A R h s b) / 2

theorem density_outside (F : Frame) (ht : 0 ≤ F.t) (hR : 0 < R)
    (h : ℝ) (w : Site) (x : Point 2) (hx : x ∉ Metric.closedBall 0 (4*R + 1)) :
    density F R h w (siteAt F x) = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have ha := abs_norm_sub_norm_le (F.position (siteAt F x)) x
  rw [← dist_eq_norm] at ha
  have hh := (abs_le.mp (ha.trans ((F.position_dist x).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr ht))))).1
  rw [density, cut_zero hR (by linarith only [hh,hx]), zero_mul, zero_mul]

theorem integrand_outside (hR : 0 < R) (h s b : ℝ) (x : Point 2)
    (hx : x ∉ Metric.closedBall 0 (4*R + 1)) : integrand A R h s b x = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [integrand, cut_zero hR (by linarith only [hx]), zero_mul, zero_mul]

theorem average_eq {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X) (R h s : ℝ) :
    average A R h s = (∫ b in Icc (-1:ℝ) 1, bump b * localValue A R h s b) / 2 := by
  rw [average, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro b hb
  rw [bump_support (lt_of_not_ge (fun he => hb (abs_le.mp he))), zero_mul]

include hF ht hν hu

theorem sum_limit (hh : 0 < h) (hr : 4*h < exp (s-1)) (hR : 0 < R) (hb : |b| ≤ 1)
    (hv : Tendsto v u (𝓝 b)) :
    Tendsto (fun i => (F i).traceSum R h ((F i).tracePoint s (v i)) / a i) u
      (𝓝 (localValue A R h s b)) := by
  let S := Metric.closedBall (0:Point 2) (4*R+1)
  let w (i : ℕ) := (F i).tracePoint s (v i)
  let f (i : ℕ) (x : Point 2) := density (F i) R h (w i) (siteAt (F i) x) / a i
  have hf : Varying u S f (integrand A R h s b) := by
    intro x hx z hz
    exact moving A hF ht hν hh hr R hb hv
      (z := fun i => siteAt (F i) (z i))
      (Lattice.position_limit ht (hz.mono_right nhdsWithin_le_nhds))
  have hi := hf.integral (μ := volume) hu (isCompact_closedBall _ _)
    (.of_forall fun i => ((cell (F i) hR h (w i)).1.div_const
      (a i)).integrableOn.aestronglyMeasurable)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (integrand_outside A hR h s b)] at hi
  refine hi.congr' ?_
  filter_upwards [ht.eventually_ge_atTop 0] with i hti
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold f
    rw [integral_div, (cell (F i) hR h (w i)).2]
  intro x hx
  unfold f
  rw [density_outside (F i) hti hR _ _ _ hx, zero_div]

theorem average_limit (hh : 0 < h) (hr : 4*h < exp (s-1)) (hR : 0 < R) :
    Tendsto (fun i => (F i).traceAverage R h s / a i) u (𝓝 (average A R h s)) := by
  let f (i : ℕ) (b : ℝ) := bump b * (F i).traceSum R h ((F i).tracePoint s b) / a i
  have hv : Varying u (Icc (-1:ℝ) 1) f (fun b => bump b * localValue A R h s b) := by
    intro b hb v hv
    have ht' := hv.mono_right nhdsWithin_le_nhds
    refine (((bump_smooth.continuous.tendsto _).comp ht').mul
      (sum_limit A hF ht hν hu hh hr hR (abs_le.mpr hb) ht')).congr fun i => ?_
    exact (mul_div_assoc ..).symm
  have hi := hv.integral (μ := volume) hu isCompact_Icc (.of_forall fun i =>
    ((integrable_trace (F i) R h s).div_const (a i)).integrableOn.aestronglyMeasurable)
  rw [average_eq A R h s]
  refine (hi.div_const 2).congr fun i => ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold f
    rw [integral_div, Frame.traceAverage, div_right_comm]
  intro t ht'
  unfold f
  rw [bump_support (lt_of_not_ge (fun he => ht' (abs_le.mp he))), zero_mul, zero_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
