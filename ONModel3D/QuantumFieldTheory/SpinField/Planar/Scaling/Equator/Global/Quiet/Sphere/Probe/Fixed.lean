module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Source.Hemisphere
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In the cluster's original probability space, the unit-normalized
response of a compact cap gives the derivative on the full sphere.
Its two-term estimate has the same finite part in the curvature
primitive and the hemisphere. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Critical.Interaction MeasureTheory Set Filter Real
open NonGaussian (betaChi)
open Peak.Curvature (HasPart)
open Loop.Source (hemisphere leading)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {p : RealTest} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (h : Scales μ Δ)
    (hc : Conformal (Magnetic.kernel μ) Δ)

include hc

theorem profile_fixed {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    profile (freeEnergy hν hS hp hμ h) (3-Δ) s =
      (3-Δ) * response (calibrate hν hS hp hμ h).2.1 hs := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hw := hg.allOrders hν hS hp hμ hc
  have ha := calibrate hν hS hp hμ h
  obtain ⟨_,_,hl⟩ := hμ
  have hr := profile_eq ha.2.1 ha.2.2 ha.1 h
    (Recovery.Plane.mirror_preserving hν hS hl) hw.1 hs
  rw [weight_volume,div_self (by positivity),one_mul] at hr
  exact hr

theorem finite_part {a b A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ hs : s ∈ Ioc (0:ℝ) 1,
      |response (calibrate hν hS hp hμ h).2.1 hs - (a + b * s)| ≤ A * s ^ 2) :
    let F := freeEnergy hν hS hp hμ h
    let d := 3-Δ
    let u := 2*π^2*d
    ∃ f : ℝ, Tendsto (fun t => F t - leading (1/d) (u*a/3) (u*b) t) atTop (𝓝 f) ∧
      HasPart (profile F d) f ∧
      ∀ᶠ t in atTop, |hemisphere (1/d) F t - (f + 2 / 3 * (u*b) * t ^ (1/d))| ≤
        4 / 3 * (u*A) * t ^ (-(1/d)) := by
  let F := freeEnergy hν hS hp hμ h
  let d := 3-Δ
  let u := 2*π^2*d
  have hd : 0 < d := by
    dsimp [d]
    linarith only [(calibrate hν hS hp hμ h).1.2]
  have hu : 0 < u := by unfold u; positivity
  have hm : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |2*π^2/d * profile F d s - (3*(1/d)*(u*a/3) + (1/d)*(u*b)*s)| ≤
      (1/d)*(u*A)*s^2 := by
    filter_upwards [hb,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos))] with s he h₀ h₁
    have hs : s ∈ Ioc (0:ℝ) 1 := ⟨h₀,le_of_lt h₁⟩
    have hr : profile F d s = d * response (calibrate hν hS hp hμ h).2.1 hs :=
      profile_fixed hν hS hp hμ h hc hs
    have ht := mul_le_mul_of_nonneg_left (he hs) (show 0 ≤ 2*π^2 by positivity)
    rw [← abs_of_pos (show 0 < 2*π^2 by positivity),← abs_mul,
      abs_of_pos (show 0 < 2*π^2 by positivity)] at ht
    rw [hr]
    unfold u
    convert ht using 1
    · congr 1
      field_simp
    · field_simp
  obtain ⟨f,hf,ht⟩ := Loop.Source.hemisphere_limit
    (F := F) (M := fun s => 2*π^2/d * profile F d s)
    (one_div_pos.mpr hd) (mul_nonneg hu.le hA)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => freeEnergy_profile hν hS hp hμ h ht) hm
  exact ⟨f,hf,hasPart (smooth_freeEnergy hν hS hp hμ h)
    (freeEnergy_zero hν hS hp hμ h) hd ⟨_,_,hf⟩,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
