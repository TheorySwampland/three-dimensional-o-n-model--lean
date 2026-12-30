module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTrace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTraceReal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Hankel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabIntegral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The field read by a window of the plane at time zero, as the limit of
thin slabs. The rate of convergence depends only on the support and the
height of the window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open Equator.Magnetic (kernel)
open Recovery.Plane (space)
open Rigid (line)
open Rigid.Special.Axis
open Rigid.Special.Axis.Margin (fieldLeg slabTest slabTime slabTime_mass slabTime_nonneg slabTime_shrinks)
open Rigid.Special.Axis.Transfer (planePair planePair_integrable planePair_continuous)
open scoped Topology ContDiff InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2}

private theorem ae_ne : ∀ᵐ p : Plane × Plane, p.1 ≠ p.2 := by
  have he := (measurePreserving_prod_sub_swap (volume : Measure Plane) volume).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : Plane)))
  exact he.mono fun _ hp => sub_ne_zero.mp hp

/-- A plateau of height one on the ball of radius R. -/
private noncomputable def plateau (R : ℝ) (x : Plane) : ℝ := max 0 (min 1 (R+1-‖x‖))

private theorem plateau_continuous (R : ℝ) : Continuous (plateau R) := by
  unfold plateau
  fun_prop

private theorem plateau_nonneg (R : ℝ) (x : Plane) : 0 ≤ plateau R x := le_max_left _ _

private theorem plateau_compact (R : ℝ) : HasCompactSupport (plateau R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) (R+1)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_not_gt fun h => hx ?_
  exact max_eq_left ((min_le_right _ _).trans (by linarith only [h]))

private theorem plateau_one {R : ℝ} {x : Plane} (h : ‖x‖ ≤ R) : plateau R x = 1 := by
  rw [plateau, min_eq_left (by linarith only [h]), max_eq_right zero_le_one]

/-- The mean of a function over two short time windows. -/
private theorem average_le {F : ℝ → ℝ} (hF : Continuous F) {δ ε : ℝ} (h : ∀ t, |t| < δ → |F t - F 0| ≤ ε)
    {n m : ℕ} (hn : tsupport (slabTime n) ⊆ Metric.ball 0 (δ/2))
    (hm : tsupport (slabTime m) ⊆ Metric.ball 0 (δ/2)) :
    |(∫ z : ℝ × ℝ, slabTime n z.1 * slabTime m z.2 * F (z.2 - z.1)) - F 0| ≤ ε := by
  let w (z : ℝ × ℝ) := slabTime n z.1 * slabTime m z.2
  have ht (k : ℕ) : Continuous (slabTime k) := by
    have hc := (Margin.slab_smooth (ψ := fun _ : Plane => (1:ℝ)) k contDiff_const).continuous
    have he : Continuous (fun t : ℝ => Margin.slab k (fun _ : Plane => (1:ℝ)) (t,0)) :=
      hc.comp (continuous_id.prodMk (continuous_const (y := (0:Plane))))
    simpa only [Margin.slab, mul_one] using he
  have hw : Continuous w := ((ht n).comp continuous_fst).mul ((ht m).comp continuous_snd)
  have hwK : HasCompactSupport w := by
    have hc := isCompact_closedBall (0:ℝ) (δ/2)
    refine HasCompactSupport.of_support_subset_isCompact (hc.prod hc) fun z hz => ?_
    change w z ≠ 0 at hz
    exact ⟨Metric.ball_subset_closedBall (hn (subset_tsupport _ (left_ne_zero_of_mul hz))),
      Metric.ball_subset_closedBall (hm (subset_tsupport _ (right_ne_zero_of_mul hz)))⟩
  have hi : Integrable w := hw.integrable_of_hasCompactSupport hwK
  have hmass : (∫ z, w z) = 1 := by
    unfold w
    rw [Measure.volume_eq_prod, integral_prod_mul, slabTime_mass, slabTime_mass, one_mul]
  have hFc : Continuous (fun z : ℝ × ℝ => F (z.2-z.1)) := hF.comp (continuous_snd.sub continuous_fst)
  have hiF : Integrable (fun z => w z * F (z.2-z.1)) :=
    (hw.mul hFc).integrable_of_hasCompactSupport hwK.mul_right
  calc
    _ = |∫ z, w z * (F (z.2-z.1) - F 0)| := by
      simp_rw [mul_sub]
      rw [integral_sub hiF (hi.mul_const _), integral_mul_const, hmass, one_mul]
    _ ≤ ∫ z, w z * ε := abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ => abs_nonneg _) (hi.mul_const _) (.of_forall fun z => by
        change |w z * (F (z.2-z.1) - F 0)| ≤ w z * ε
        have hw₀ : 0 ≤ w z := mul_nonneg (slabTime_nonneg n _) (slabTime_nonneg m _)
        rw [abs_mul, abs_of_nonneg hw₀]
        by_cases hz : w z = 0
        · simp [hz]
        have h₁ : |z.1| < δ/2 := by
          simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
            hn (subset_tsupport (slabTime n) (left_ne_zero_of_mul hz))
        have h₂ : |z.2| < δ/2 := by
          simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
            hm (subset_tsupport (slabTime m) (right_ne_zero_of_mul hz))
        exact mul_le_mul_of_nonneg_left (h _ ((abs_sub _ _).trans_lt (by linarith only [h₁,h₂]))) hw₀))
    _ = ε := by rw [integral_mul_const, hmass, one_mul]

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)
include hν hS hp hQ

/-- The change of the plane pairing in time is controlled by a larger window. -/
private theorem pair_change {g χ : Plane → ℝ} {a : ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (h : ∀ x, |g x| ≤ a * χ x) (t : ℝ) :
    |planePair Q g g t - planePair Q g g 0| ≤ a^2 * (planePair Q χ χ 0 - planePair Q χ χ t) := by
  let k (s : ℝ) (z : Plane × Plane) :=
    kernel Q 2 ![0,0] ![Reading.event.symm (0,z.1),Reading.event.symm (s,z.2)]
  have hi (s : ℝ) := planePair_integrable hν hS hp hQ hg hg hgc hgc 0 s
  have hj (s : ℝ) := planePair_integrable hν hS hp hQ hχ hχ hχc hχc 0 s
  have hk : ∀ᵐ z : Plane × Plane, k t z ≤ k 0 z := by
    filter_upwards [ae_ne] with z hz
    have hs (s : ℝ) : Reading.event.symm (0,z.1) ≠ Reading.event.symm (s,z.2) :=
      fun h => hz (congrArg Prod.snd (Reading.event.symm.injective h))
    have hsq (s : ℝ) : radius (Reading.event.symm (0,z.1) - Reading.event.symm (s,z.2)) ^ 2 =
        s^2 + ‖z.1-z.2‖^2 := by
      rw [← Reading.event.symm.map_sub]
      change radius (NonGaussian.Harmonic.Spectrum.place (0-s) (z.1-z.2)) ^ 2 = _
      rw [Collision.radius_eq_length, NonGaussian.Harmonic.Spectrum.place_sq, zero_sub, neg_sq]
    have h₀ := Collision.radius_pos (sub_ne_zero.mpr (hs 0))
    have h₁ := Collision.radius_pos (sub_ne_zero.mpr (hs t))
    change kernel Q 2 _ _ ≤ kernel Q 2 _ _
    rw [Rigid.radial hν hS hp hQ (hs t), Rigid.radial hν hS hp hQ (hs 0)]
    refine (Rigid.line_order hν hS hp hQ h₀ ?_).2
    apply (sq_le_sq₀ h₀.le h₁.le).mp
    rw [hsq, hsq]
    nlinarith only [sq_nonneg t]
  have he : planePair Q g g t - planePair Q g g 0 =
      ∫ z : Plane × Plane, (k t z - k 0 z) * g z.1 * g z.2 := by
    rw [planePair, planePair, ← integral_sub (hi t) (hi 0)]
    exact integral_congr_ae (.of_forall fun z => by dsimp only [k]; ring)
  have he' : a^2 * (planePair Q χ χ 0 - planePair Q χ χ t) =
      ∫ z : Plane × Plane, a^2 * ((k 0 z - k t z) * χ z.1 * χ z.2) := by
    rw [integral_const_mul, planePair, planePair, ← integral_sub (hj 0) (hj t)]
    congr 1
    exact integral_congr_ae (.of_forall fun z => by dsimp only [k]; ring)
  rw [he, he']
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((((hj 0).sub (hj t)).congr (.of_forall fun z => by
      change _ - _ = (k 0 z - k t z) * χ z.1 * χ z.2
      dsimp only [k]
      ring)).const_mul _) ?_)
  filter_upwards [hk] with z hz
  rw [abs_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr hz)]
  have h₁ := h z.1
  have h₂ := h z.2
  calc _ ≤ -(k t z - k 0 z) * (a * χ z.1) * (a * χ z.2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by linarith only [hz])) h₂ (abs_nonneg _)
          (mul_nonneg (by linarith only [hz]) ((abs_nonneg _).trans h₁))
    _ = _ := by ring

/-- Thin slabs approach the trace at a rate that depends only on the
support and the height of the window. -/
theorem slab_uniform (hm : RepresentsMoments Q M) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (a : ℝ) (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
      (Y : space Q), 0 ≤ a → (∀ x, |g x| ≤ a) → (∀ x, R < ‖x‖ → g x = 0) →
      Tendsto (fun n => fieldLeg hm (slabTest n hg hgc)) atTop (𝓝 Y.val) →
        ‖fieldLeg hm (slabTest n hg hgc) - Y.val‖ ≤ a * ε := by
  have hP := planePair_continuous hν hS hp hQ (plateau_continuous R) (plateau_continuous R)
    (plateau_compact R) (plateau_compact R)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hP.continuousAt (x := 0)) (ε^2/4) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (slabTime_shrinks (δ/2) (half_pos hδ))
  refine ⟨N,fun n hn a g hg hgc Y ha hb hz hY => ?_⟩
  have hdom (x : Plane) : |g x| ≤ a * plateau R x := by
    rcases le_or_gt ‖x‖ R with h | h
    · rw [plateau_one h, mul_one]
      exact hb x
    · rw [hz x h, abs_zero]
      exact mul_nonneg ha (plateau_nonneg R x)
  have hc (t : ℝ) (ht : |t| < δ) : |planePair Q g g t - planePair Q g g 0| ≤ a^2 * (ε^2/4) := by
    refine (pair_change hν hS hp hQ hg.continuous hgc (plateau_continuous R) (plateau_compact R) hdom t).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    have h := hd (x := t) (by rwa [Real.dist_eq, sub_zero])
    rw [dist_comm, Real.dist_eq] at h
    exact (le_abs_self _).trans h.le
  have hPg := planePair_continuous hν hS hp hQ hg.continuous hg.continuous hgc hgc
  obtain ⟨b,hv,hl⟩ := id hQ
  let v (n : ℕ) := fieldLeg hm (slabTest n hg hgc)
  have hpair (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) :
      |(⟪v i,v j⟫_ℂ).re - planePair Q g g 0| ≤ a^2 * (ε^2/4) := by
    rw [show ⟪v i,v j⟫_ℂ = _ from Margin.fieldLeg_slab_pair hν hS hv hl hp hQ hm hg hgc hg hgc i j,
      Complex.ofReal_re]
    exact average_le hPg hc (hN i hi) (hN j hj)
  have hsq (m : ℕ) (hm' : N ≤ m) : ‖v n - v m‖ ≤ a * ε := by
    refine le_of_sq_le_sq ?_ (mul_nonneg ha hε.le)
    rw [norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h₁ := abs_le.mp (hpair n n hn hn)
    have h₂ := abs_le.mp (hpair n m hn hm')
    have h₃ := abs_le.mp (hpair m m hm' hm')
    change (⟪v n,v n⟫_ℂ).re - 2 * (⟪v n,v m⟫_ℂ).re + (⟪v m,v m⟫_ℂ).re ≤ _
    rw [mul_pow]
    linarith only [h₁.2,h₂.1,h₃.2]
  exact le_of_tendsto (tendsto_const_nhds.sub hY).norm (eventually_atTop.mpr ⟨N,hsq⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
