module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Major
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Hankel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Plane-smeared two-point readings extend continuously to equal times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open Equator.Magnetic (kernel)
open Margin (slabTime slabTime_mass slabTime_nonneg slabTime_shrinks)
open scoped Topology

def planePair (Q : FieldLaw 2) (f g : Plane → ℝ) (s : ℝ) : ℝ :=
  ∫ p : Plane × Plane,
    kernel Q 2 ![0,0] ![Reading.event.symm (0,p.1),Reading.event.symm (s,p.2)] * f p.1 * g p.2

private def sliceRadius (u v : ℝ) (p : Plane × Plane) : ℝ :=
  radius (Reading.event.symm (u,p.1) - Reading.event.symm (v,p.2))

private def sliceKernel (Q : FieldLaw 2) (u v : ℝ) (p : Plane × Plane) : ℝ :=
  kernel Q 2 ![0,0] ![Reading.event.symm (u,p.1),Reading.event.symm (v,p.2)]

private theorem plane_ae_ne : ∀ᵐ p : Plane × Plane, p.1 ≠ p.2 := by
  have he := (measurePreserving_prod_sub_swap (volume : Measure Plane) volume).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : Plane)))
  exact he.mono fun _ hp => sub_ne_zero.mp hp

private theorem slice_separated (u v : ℝ) {p : Plane × Plane} (hp : p.1 ≠ p.2) :
    Reading.event.symm (u,p.1) ≠ Reading.event.symm (v,p.2) :=
  fun h => hp (congrArg Prod.snd (Reading.event.symm.injective h))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {q : ℝ} {f g : Plane → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)
include hν hS hp hQ

private theorem slice_aestronglyMeasurable (hf : Continuous f) (hg : Continuous g) (u v : ℝ) :
    AEStronglyMeasurable (fun z : Plane × Plane => sliceKernel Q u v z * f z.1 * g z.2) volume := by
  classical
  let D : Set (Plane × Plane) := {z | z.1 ≠ z.2}
  have hR : Continuous (sliceRadius u v) := Collision.radius_continuous.comp
    ((Reading.event.symm.continuous.comp (continuous_const.prodMk continuous_fst)).sub
      (Reading.event.symm.continuous.comp (continuous_const.prodMk continuous_snd)))
  have hL : ContinuousOn (fun z => line Q (sliceRadius u v z)) D :=
    (continuous_line hν hS hp hQ).comp hR.continuousOn fun _ hz =>
      Collision.radius_pos (sub_ne_zero.mpr (slice_separated u v hz))
  have hD : MeasurableSet D := (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  have hk : AEStronglyMeasurable (sliceKernel Q u v) volume := by
    refine (hL.measurable_piecewise (continuousOn_const (c := (0:ℝ))) hD).aestronglyMeasurable.congr ?_
    filter_upwards [plane_ae_ne] with z hz
    rw [Set.piecewise,ite_eq_left (show z ∈ D from hz)]
    exact (Rigid.radial hν hS hp hQ (slice_separated u v hz)).symm
  exact (hk.mul (hf.comp continuous_fst).measurable.aestronglyMeasurable).mul
    (hg.comp continuous_snd).measurable.aestronglyMeasurable

/-- The local plane singularity and the remaining bounded part share one constant. -/
private def envelope (B : ℝ) (f g : Plane → ℝ) (z : Plane × Plane) : ℝ :=
  B * (‖z.1-z.2‖ ^ (-(3/2:ℝ)) * |f z.1| * |g z.2|) + B * (|f z.1| * |g z.2|)

omit hν hS hp hQ in
private theorem envelope_integrable (B : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) : Integrable (envelope B f g) := by
  have h₁ := plane_weighted_integrable (q := 3/2) (by norm_num) hf hg hfK hgK
  have h₀ := plane_weighted_integrable (q := 0) (by norm_num) hf hg hfK hgK
  simp only [neg_zero,Real.rpow_zero,one_mul] at h₀
  exact (h₁.const_mul B).add (h₀.const_mul B)

private theorem slice_bound (f g : Plane → ℝ) : ∃ B : ℝ, ∀ u v : ℝ,
    ∀ᵐ z : Plane × Plane, ‖sliceKernel Q u v z * f z.1 * g z.2‖ ≤ envelope B f g z := by
  obtain ⟨B,_,hb⟩ := line_major hν hS hp hQ
  refine ⟨B,fun u v => ?_⟩
  filter_upwards [plane_ae_ne] with z hz
  have hd : ‖z.1-z.2‖ ≤ sliceRadius u v z := norm_sub_le_event_radius u v z.1 z.2
  have ht : 0 < ‖z.1-z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hr := ht.trans_le hd
  have hn := (line_order hν hS hp hQ hr le_rfl).1
  have hk : sliceKernel Q u v z = line Q (sliceRadius u v z) :=
    Rigid.radial hν hS hp hQ (slice_separated u v hz)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,hk,abs_of_nonneg hn]
  calc
    _ ≤ (B * (‖z.1-z.2‖ ^ (-(3/2:ℝ)) + 1)) * |f z.1| * |g z.2| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((line_order hν hS hp hQ ht hd).2.trans (hb _ ht)) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by unfold envelope; ring

theorem planePair_integrable (hf : Continuous f) (hg : Continuous g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g)
    (u v : ℝ) : Integrable (fun z : Plane × Plane =>
      kernel Q 2 ![0,0] ![Reading.event.symm (u,z.1),Reading.event.symm (v,z.2)] * f z.1 * g z.2) := by
  obtain ⟨B,hb⟩ := slice_bound hν hS hp hQ f g
  exact (envelope_integrable B hf hg hfK hgK).mono'
    (slice_aestronglyMeasurable hν hS hp hQ hf hg u v) (hb u v)

theorem planePair_translate (u v : ℝ) :
    (∫ z : Plane × Plane, kernel Q 2 ![0,0]
      ![Reading.event.symm (u,z.1),Reading.event.symm (v,z.2)] * f z.1 * g z.2) =
      planePair Q f g (v-u) := by
  refine integral_congr_ae ?_
  filter_upwards [plane_ae_ne] with z hz
  have he : (u,z.1) - (v,z.2) = (0,z.1) - (v-u,z.2) :=
    Prod.ext (by change u-v = 0-(v-u); ring) rfl
  have hr : sliceRadius u v z = sliceRadius 0 (v-u) z := by
    unfold sliceRadius
    rw [← Reading.event.symm.map_sub,← Reading.event.symm.map_sub,he]
  change sliceKernel Q u v z * f z.1 * g z.2 = sliceKernel Q 0 (v-u) z * f z.1 * g z.2
  have h₁ : sliceKernel Q u v z = line Q (sliceRadius u v z) :=
    Rigid.radial hν hS hp hQ (slice_separated u v hz)
  have h₂ : sliceKernel Q 0 (v-u) z = line Q (sliceRadius 0 (v-u) z) :=
    Rigid.radial hν hS hp hQ (slice_separated 0 (v-u) hz)
  rw [h₁,h₂,hr]

theorem planePair_continuous
    (hf : Continuous f) (hg : Continuous g) (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) :
    Continuous (planePair Q f g) := by
  obtain ⟨B,hb⟩ := slice_bound hν hS hp hQ f g
  apply continuous_iff_continuousAt.mpr
  intro s
  refine tendsto_integral_filter_of_dominated_convergence (envelope B f g)
    (Eventually.of_forall (slice_aestronglyMeasurable hν hS hp hQ hf hg 0))
    (Eventually.of_forall (hb 0))
    (envelope_integrable B hf hg hfK hgK) ?_
  filter_upwards [plane_ae_ne] with z hz
  have hR : Continuous (fun s => sliceRadius 0 s z) := Collision.radius_continuous.comp
    (continuous_const.sub (Reading.event.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  have hL : Continuous (fun s => line Q (sliceRadius 0 s z)) :=
    (continuous_line hν hS hp hQ).comp_continuous hR fun s =>
      Collision.radius_pos (sub_ne_zero.mpr (slice_separated 0 s hz))
  have he (s : ℝ) : sliceKernel Q 0 s z = line Q (sliceRadius 0 s z) :=
    Rigid.radial hν hS hp hQ (slice_separated 0 s hz)
  change Tendsto (fun t => sliceKernel Q 0 t z * f z.1 * g z.2) (𝓝 s)
    (𝓝 (sliceKernel Q 0 s z * f z.1 * g z.2))
  simp only [he]
  exact ((hL.mul continuous_const).mul continuous_const).continuousAt

omit hν hS hp hQ in
private theorem slab_average_tendsto {F : ℝ → ℝ} (hF : Continuous F) (s : ℝ) :
    Tendsto (fun nm : ℕ × ℕ => ∫ z : ℝ × ℝ,
      slabTime nm.1 z.1 * slabTime nm.2 z.2 * F (s + z.2 - z.1)) atTop (𝓝 (F s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (show ContinuousAt F s from hF.continuousAt)
    (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (slabTime_shrinks (δ/2) (half_pos hδ))
  refine eventually_atTop_prod_self.mpr ⟨N,fun n m hn hm => ?_⟩
  let w (z : ℝ × ℝ) := slabTime n z.1 * slabTime m z.2
  have ht (k : ℕ) : Continuous (slabTime k) := by
    have hc := (Margin.slab_smooth (ψ := fun _ : Plane => (1:ℝ)) k contDiff_const).continuous
    have he : Continuous (fun t : ℝ => Margin.slab k (fun _ : Plane => (1:ℝ)) (t,0)) :=
      hc.comp (continuous_id.prodMk (continuous_const (y := (0:Plane))))
    simpa only [Margin.slab,mul_one] using he
  have hw : Continuous w :=
    ((ht n).comp continuous_fst).mul ((ht m).comp continuous_snd)
  have hwK : HasCompactSupport w := by
    have hc := isCompact_closedBall (0:ℝ) (δ/2)
    refine HasCompactSupport.of_support_subset_isCompact (hc.prod hc) ?_
    intro z hz
    change w z ≠ 0 at hz
    exact ⟨Metric.ball_subset_closedBall (hN n hn (subset_tsupport _ (left_ne_zero_of_mul hz))),
      Metric.ball_subset_closedBall (hN m hm (subset_tsupport _ (right_ne_zero_of_mul hz)))⟩
  have hi : Integrable w := hw.integrable_of_hasCompactSupport hwK
  have hmass : (∫ z, w z) = 1 := by
    unfold w
    rw [Measure.volume_eq_prod,integral_prod_mul,slabTime_mass,slabTime_mass,one_mul]
  have hFc : Continuous (fun z : ℝ × ℝ => F (s+z.2-z.1)) :=
    hF.comp ((continuous_const.add continuous_snd).sub continuous_fst)
  have hiF : Integrable (fun z => w z * F (s+z.2-z.1)) :=
    (hw.mul hFc).integrable_of_hasCompactSupport hwK.mul_right
  change dist (∫ z, w z * F (s+z.2-z.1)) (F s) < ε
  rw [Real.dist_eq]
  calc
    _ = |∫ z, w z * (F (s+z.2-z.1) - F s)| := by
      simp_rw [mul_sub]
      rw [integral_sub hiF (hi.mul_const _),integral_mul_const,hmass,one_mul]
    _ ≤ ∫ z, w z * (ε/2) := abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ => abs_nonneg _) (hi.mul_const _) (.of_forall fun z => by
        change |w z * (F (s+z.2-z.1) - F s)| ≤ w z * (ε/2)
        have hw₀ : 0 ≤ w z := mul_nonneg (slabTime_nonneg n _) (slabTime_nonneg m _)
        rw [abs_mul,abs_of_nonneg hw₀]
        by_cases hz : w z = 0
        · simp [hz]
        have h₁ : |z.1| < δ/2 := by
          have h := hN n hn (subset_tsupport (slabTime n) (left_ne_zero_of_mul hz))
          simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using h
        have h₂ : |z.2| < δ/2 := by
          have h := hN m hm (subset_tsupport (slabTime m) (right_ne_zero_of_mul hz))
          simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using h
        have hd : dist (s+z.2-z.1) s < δ := by
          rw [Real.dist_eq,show s+z.2-z.1-s = z.2-z.1 by ring]
          exact (abs_sub _ _).trans_lt (by linarith only [h₁,h₂])
        have hc : |F (s+z.2-z.1) - F s| ≤ ε/2 := by simpa only [Real.dist_eq] using (hnear hd).le
        exact mul_le_mul_of_nonneg_left hc hw₀))
    _ < ε := by rw [integral_mul_const,hmass,one_mul]; exact half_lt_self hε

theorem planePair_slab_limit
    (hf : Continuous f) (hg : Continuous g) (hfK : HasCompactSupport f) (hgK : HasCompactSupport g)
    (s : ℝ) :
    Tendsto (fun nm : ℕ × ℕ => ∫ z : ℝ × ℝ,
      slabTime nm.1 z.1 * slabTime nm.2 z.2 * planePair Q f g (s + z.2 - z.1))
      atTop (𝓝 (planePair Q f g s)) :=
  slab_average_tendsto (planePair_continuous hν hS hp hQ hf hg hfK hgK) s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
