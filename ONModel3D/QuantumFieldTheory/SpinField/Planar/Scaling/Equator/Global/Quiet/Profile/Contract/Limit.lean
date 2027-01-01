module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Accuracy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Along a common lattice subsequence the normalized contracted
reading converges to the same spherical profile for every fixed L.
The outer cutoff can tend to infinity at any rate. -/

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

include hν hS hp

theorem ball_limit (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P))
    (h₀ : 0 < s) (hL : side s ≤ L) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => mean (actual ν S (t i)) (front hν (t i) h₀.le hr) (cap hν (t i) h₀ hL)) atTop
      (𝓝 (mean (Rigid.normalizedLaw P) (roundTest Δ h₀.le hr) (poleTest Δ h₀ hL))) := by
  obtain ⟨w,hw,η,hη,hη₀,hf,hc⟩ := window_accuracy hν hS hp hP hs ht hl h₀ hL hr
  exact moving_mean hν hS (actual_limit hν hS hp hP hs ht hl)
    (roundTest_window Δ h₀.le hr) (pole_window Δ h₀ hL) hw
    (.of_forall fun i => front_window hν h₀.le hr (t i))
    (.of_forall fun i => cap_window hν h₀ hL (t i)) hη hη₀ (.of_forall hf) (.of_forall hc)

/-- The magnetic profile has the spherical profile of the limit law as its limit. -/
theorem magnetic_limit (hQ : P ∈ clusterLaws ν S p) (hs : Scales P Δ)
    (hc : Conformal (Magnetic.kernel P) Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P))
    (h₀ : 0 < s) (hL : side s ≤ L) {R : ℕ → ℝ → ℝ} (hR : ∀ i s, 0 < R i s) (hr : Tendsto (fun i => R i s) atTop atTop) :
    Tendsto (fun i => codim ν (t i) * (mean (actual ν S (t i)) (front hν (t i) h₀.le (hR i s))
      (cap hν (t i) h₀ hL) / capVolume s L)) atTop
      (𝓝 (profile (freeEnergy hν hS hp hQ hs) (3-Δ) s)) := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hw := hg.allOrders hν hS hp hQ hc
  have ha := calibrate hν hS hp hQ hs
  obtain ⟨_,_,hcl⟩ := id hQ
  have hmodel := pole_limit ha.2.1 ha.2.2 ha.1 hs (Recovery.Plane.mirror_preserving hν hS hcl) hw.1 h₀ hL
    (R := fun n : ℕ => (n:ℝ)+1) (fun n => by positivity)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hd : 0 < 3-Δ := by linarith only [ha.1.2]
  have hv := capVolume_pos h₀ hL
  let y := profile (freeEnergy hν hS hp hQ hs) (3-Δ) s/(3-Δ)*capVolume s L
  let A (n : ℕ) := mean (Rigid.normalizedLaw P) (roundTest Δ h₀.le (by positivity : (0:ℝ) < n+1))
    (poleTest Δ h₀ hL)
  have hA : Tendsto A atTop (𝓝 y) := by
    refine ((hmodel.div_const (3-Δ)).mul_const (capVolume s L)).congr fun n => ?_
    rw [mul_div_cancel_left₀ _ hd.ne',div_mul_cancel₀ _ hv.ne']
    rfl
  have hpole : Tendsto (fun i => mean (actual ν S (t i)) (front hν (t i) h₀.le (hR i s))
      (cap hν (t i) h₀ hL)) atTop (𝓝 y) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    obtain ⟨r₀,hr₀,htail⟩ := tail_small hν hS h₀ (by positivity : (0:ℝ) < e/3)
    obtain ⟨n,hn₁,hn₂⟩ := ((Metric.tendsto_nhds.mp hA (e/3) (by positivity)).and
      ((tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
        r₀)).exists
    have hn : (0:ℝ) < n+1 := by positivity
    have hball := ball_limit hν hS hp hQ hs ht hl h₀ hL hn
    filter_upwards [Metric.tendsto_nhds.mp hball (e/3) (by positivity),
      hr.eventually_ge_atTop ((n:ℝ)+1)] with i hi hRi
    have h₁ := htail hL (t i) hn (hR i s) hn₂ hRi
    rw [Real.dist_eq] at hi hn₁ ⊢
    have e₁ := abs_lt.mp hi
    have e₂ := abs_lt.mp hn₁
    exact abs_lt.mpr ⟨by linarith only [h₁.1,e₁.1,e₂.1,he],by linarith only [h₁.2,e₁.2,e₂.2]⟩
  have hco : Tendsto (fun i => codim ν (t i)) atTop (𝓝 (3-Δ)) := by
    have h := ((slope_limit hν hS hp hQ hs ht hl).div_const 2).const_add 3
    rwa [show 3 + -(2*Δ)/2 = 3-Δ by ring] at h
  have hf := hco.mul (hpole.div_const (capVolume s L))
  have he : (3-Δ)*(y/capVolume s L) = profile (freeEnergy hν hS hp hQ hs) (3-Δ) s := by
    dsimp only [y]
    rw [mul_div_cancel_right₀ _ hv.ne',mul_div_cancel₀ _ hd.ne']
  rwa [he] at hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract
end
