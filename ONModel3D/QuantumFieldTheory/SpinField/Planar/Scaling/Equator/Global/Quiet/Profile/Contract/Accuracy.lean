module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use one compact majorant for both moving tests. It also
controls the discrepancy in their lattice Riemann sums. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Response (mesh)
open Sphere
open Sphere.Probe (mean)
open Rigid.Special (primaryLaws)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {Δ : ℝ} {t : ℕ → ℝ} {s L : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem pole_window (Δ : ℝ) (h₀ : 0 < s) (hL : side s ≤ L) :
    Collision.Window (poleTest Δ h₀ hL) := by
  refine ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point 2) 1)
    fun x hx => ?_,fun x => ?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    refine le_of_not_gt fun h => hx ?_
    rw [poleTest_apply,flat_zero h₀ hL (outside hL h),mul_zero]
  · rw [poleTest_apply]
    exact mul_nonneg (rpow_nonneg (chord_pos h₀.le x).le _)
      (flatWeight_nonneg 3 (curvature h₀ hL).1.le _)

include hν hS hp

theorem window_accuracy (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P))
    (h₀ : 0 < s) (hL : side s ≤ L) {r : ℝ} (hr : 0 < r) :
    ∃ w : RealTest, Collision.Window w ∧ ∃ η : ℕ → ℝ, (∀ i, 0 ≤ η i) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ i x, |front hν (t i) h₀.le hr x - roundTest Δ h₀.le hr x| ≤ η i*w x) ∧
      (∀ i x, |cap hν (t i) h₀ hL x - poleTest Δ h₀ hL x| ≤ η i*w x) := by
  let R := 2*r+2
  have hR : 0 < R := by positivity
  let w := roundTest 0 (s := 0) le_rfl hR
  have hw : Collision.Window w := roundTest_window 0 le_rfl hR
  have hw₁ (x : Point 2) (hx : QFTInfra.Foundation.radius x ≤ R) : w x = 1 := by
    dsimp only [w]
    rw [roundTest_eq 0 (s := 0) le_rfl hR hx]
    simp [Probe.base]
  let W := 1+s*R^2/4
  let g (i : ℕ) (v : ℝ) := |gain ν (t i) v - v^(-(3-Δ))|
  let η (i : ℕ) := sSup (g i '' Icc 1 W)
  have hW : 1 ≤ W := le_add_of_nonneg_right (by positivity)
  have hcont (i : ℕ) : ContinuousOn (g i) (Icc 1 W) := fun v hv => by
    have hv' : 0 < v := zero_lt_one.trans_le hv.1
    exact ((gain_smooth hν (t i) hv').continuousAt.sub
      (continuousAt_rpow_const v _ (Or.inl hv'.ne'))).abs.continuousWithinAt
  have hle (i : ℕ) (v : ℝ) (hv : v ∈ Icc 1 W) : g i v ≤ η i :=
    le_csSup (isCompact_Icc.bddAbove_image (hcont i)) ⟨v,hv,rfl⟩
  have hη (i : ℕ) : 0 ≤ η i := (abs_nonneg _).trans (hle i 1 ⟨le_rfl,hW⟩)
  have hη₀ : Tendsto η atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    filter_upwards [gain_uniform hν hS hp hP hs ht hl W (half_pos he)] with i hi
    rw [dist_zero_right,Real.norm_of_nonneg (hη i)]
    refine (csSup_le ((nonempty_Icc.mpr hW).image (g i)) ?_).trans_lt (half_lt_self he)
    rintro _ ⟨v,hv,rfl⟩
    exact hi v hv
  have hchord (x : Point 2) (hx : QFTInfra.Foundation.radius x ≤ R) : chord s x ∈ Icc 1 W := by
    refine ⟨chord_ge h₀.le x,?_⟩
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ QFTInfra.Foundation.radius x from sqrt_nonneg _) hx 2) h₀.le
    dsimp only [W]
    rw [chord]
    linarith only [this]
  have hdiff (i : ℕ) (x : Point 2) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
      (hz : R < QFTInfra.Foundation.radius x → u = 0) :
      |gain ν (t i) (chord s x)*u - chord s x^(-(3-Δ))*u| ≤ η i*w x := by
    rcases le_or_gt (QFTInfra.Foundation.radius x) R with hx | hx
    · rw [← sub_mul,abs_mul,abs_of_nonneg hu.1,hw₁ x hx,mul_one]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans (hle i _ (hchord x hx))
    · rw [hz hx,mul_zero,mul_zero,sub_zero,abs_zero]
      exact mul_nonneg (hη i) (hw.2 x)
  refine ⟨w,hw,η,hη,hη₀,?_,?_⟩
  · intro i x
    rw [front_apply,roundTest_apply]
    refine hdiff i x ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩ fun hx => ?_
    refine smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos,le_div_iff₀ (by positivity)]
    have hq : 2*r ≤ QFTInfra.Foundation.radius x := by dsimp only [R] at hx; linarith only [hx]
    have := pow_le_pow_left₀ (by positivity) hq 2
    nlinarith only [this,sq_nonneg r]
  · intro i x
    rw [cap_apply,poleTest_apply]
    refine hdiff i x ⟨flatWeight_nonneg 3 (curvature h₀ hL).1.le _,?_⟩ fun hx => ?_
    · rw [flatWeight,sub_self,neg_zero,rpow_zero,one_mul]
      exact smoothTransition.le_one _
    · have hn : 1 < ‖x‖ := by
        have := Collision.Ring.radius_le_two_norm x
        dsimp only [R] at hx
        have hx' : 2*r+2 < Interaction.radius x := hx
        linarith only [this,hx',hr]
      exact flat_zero h₀ hL (outside hL hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract
end
