module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Model
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a fixed positive curvature the magnetic profile along lengths
tending to a conformal cluster tends to the spherical curvature profile
of that cluster. The source is compared in a large ball first, and the
outer cutoff may tend to infinity in any way. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Response (mesh)
open Sphere
open Sphere.Probe (mean)
open Rigid.Special (primaryLaws)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {Δ : ℝ} {t : ℕ → ℝ} {s : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

/-- Convergence of the reading for a source in a fixed ball. -/
private theorem ball_limit (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P))
    (h₀ : 0 < s) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => mean (actual ν S (t i)) (front hν (t i) h₀.le hr) (cap hν (t i) h₀.le)) atTop
      (𝓝 (mean (Rigid.normalizedLaw P) (roundTest Δ h₀.le hr) (poleTest Δ h₀))) := by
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
  have hpole : Collision.Window (poleTest Δ h₀) := by
    refine ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point 2) 1)
      fun x hx => ?_,fun x => ?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]
      refine le_of_not_gt fun h => hx ?_
      have hf := cap_far hν h₀.le 0 x h
      rw [cap_apply] at hf
      rw [poleTest_apply,(mul_eq_zero.mp hf).resolve_left (gain_pos (chord_pos h₀.le x)).ne',mul_zero]
    · rw [poleTest_apply]
      exact mul_nonneg (rpow_nonneg (chord_pos h₀.le x).le _) (flatWeight_nonneg 3 (bend_mem h₀.le).1 _)
  refine moving_mean hν hS (actual_limit hν hS hp hP hs ht hl) (roundTest_window Δ h₀.le hr) hpole hw
    (.of_forall fun i => front_window hν h₀.le hr (t i))
    (.of_forall fun i => cap_window hν h₀.le (t i)) hη hη₀ (.of_forall fun i x => ?_)
    (.of_forall fun i x => ?_)
  · rw [front_apply,roundTest_apply]
    refine hdiff i x ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩ fun hx => ?_
    refine smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos,le_div_iff₀ (by positivity)]
    have hq : 2*r ≤ QFTInfra.Foundation.radius x := by dsimp only [R] at hx; linarith only [hx]
    have := pow_le_pow_left₀ (by positivity) hq 2
    nlinarith only [this,sq_nonneg r]
  · rw [cap_apply,poleTest_apply]
    refine hdiff i x ⟨flatWeight_nonneg 3 (bend_mem h₀.le).1 _,?_⟩ fun hx => ?_
    · rw [flatWeight,sub_self,neg_zero,rpow_zero,one_mul]
      exact smoothTransition.le_one _
    · have hn : 1 < ‖x‖ := by
        have := Collision.Ring.radius_le_two_norm x
        dsimp only [R] at hx
        have hx' : 2*r+2 < Interaction.radius x := hx
        linarith only [this,hx',hr]
      have hf := cap_far hν h₀.le 0 x hn
      rw [cap_apply] at hf
      exact (mul_eq_zero.mp hf).resolve_left (gain_pos (chord_pos h₀.le x)).ne'

/-- The magnetic profile has the spherical profile of the limit law as its limit. -/
theorem magnetic_limit (hQ : P ∈ clusterLaws ν S p) (hs : Scales P Δ)
    (hc : Conformal (Magnetic.kernel P) Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P))
    (h₀ : 0 < s) {R : ℕ → ℝ → ℝ} (hR : ∀ i s, 0 < R i s) (hr : Tendsto (fun i => R i s) atTop atTop) :
    Tendsto (fun i => magnetic hν S (t i) (R i) (hR i) s) atTop
      (𝓝 (profile (freeEnergy hν hS hp hQ hs) (3-Δ) s)) := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hw := hg.allOrders hν hS hp hQ hc
  have ha := calibrate hν hS hp hQ hs
  obtain ⟨_,_,hcl⟩ := id hQ
  have hmodel := pole_limit ha.2.1 ha.2.2 ha.1 hs (Recovery.Plane.mirror_preserving hν hS hcl) hw.1 h₀
    (R := fun n : ℕ => (n:ℝ)+1) (fun n => by positivity)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hd : 0 < 3-Δ := by linarith only [ha.1.2]
  have hv := capVolume_pos h₀.le
  let L := profile (freeEnergy hν hS hp hQ hs) (3-Δ) s/(3-Δ)*capVolume s
  let A (n : ℕ) := mean (Rigid.normalizedLaw P) (roundTest Δ h₀.le (by positivity : (0:ℝ) < n+1))
    (poleTest Δ h₀)
  have hA : Tendsto A atTop (𝓝 L) := by
    refine ((hmodel.div_const (3-Δ)).mul_const (capVolume s)).congr fun n => ?_
    rw [mul_div_cancel_left₀ _ hd.ne',div_mul_cancel₀ _ hv.ne']
    rfl
  have hpole : Tendsto (fun i => pole hν S (t i) (R i) (hR i) s) atTop (𝓝 L) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    obtain ⟨r₀,hr₀,htail⟩ := tail_small hν hS h₀ (by positivity : (0:ℝ) < e/3)
    obtain ⟨n,hn₁,hn₂⟩ := ((Metric.tendsto_nhds.mp hA (e/3) (by positivity)).and
      ((tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
        r₀)).exists
    have hn : (0:ℝ) < n+1 := by positivity
    have hball := ball_limit hν hS hp hQ hs ht hl h₀ hn
    filter_upwards [Metric.tendsto_nhds.mp hball (e/3) (by positivity),
      hr.eventually_ge_atTop ((n:ℝ)+1)] with i hi hRi
    have h₁ := htail (t i) hn (hR i s) hn₂ hRi
    rw [Real.dist_eq] at hi hn₁ ⊢
    rw [pole,dite_eq_left h₀]
    have e₁ := abs_lt.mp hi
    have e₂ := abs_lt.mp hn₁
    exact abs_lt.mpr ⟨by linarith only [h₁.1,e₁.1,e₂.1,he],by linarith only [h₁.2,e₁.2,e₂.2]⟩
  have hco : Tendsto (fun i => codim ν (t i)) atTop (𝓝 (3-Δ)) := by
    have h := ((slope_limit hν hS hp hQ hs ht hl).div_const 2).const_add 3
    rwa [show 3 + -(2*Δ)/2 = 3-Δ by ring] at h
  have hf := hco.mul (hpole.div_const (capVolume s))
  have he : (3-Δ)*(L/capVolume s) = profile (freeEnergy hν hS hp hQ hs) (3-Δ) s := by
    dsimp only [L]
    rw [mul_div_cancel_right₀ _ hv.ne',mul_div_cancel₀ _ hd.ne']
  rwa [he] at hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
