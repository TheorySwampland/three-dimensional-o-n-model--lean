module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Use a second chart at large separation. A sufficiently deep screen within the new chart estimates the original kernel with arbitrary extra gain in the smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}

def Tail (P : LengthPair) (d : ℝ) :=
  ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ T > (0:ℝ), R ≤ T^(1/d) →
    ∀ y : Point 2, R ≤ radius y →
    |scaled P d T y| ≤ (R^m)⁻¹ * (radius y ^ 6)⁻¹

theorem tail_price (D r R : ℝ) (m : ℕ)
    (hR : 1 ≤ R) (hr : R/2 ≤ r) (hD : 20^(m+7)*D*2^(m+1) ≤ R)
    (_hD' : 0 < D) :
    r^6 * (D/(r/20)^(m+7)) ≤ (R^m)⁻¹ := by
  have hr' : 0 < r := by linarith only [hR,hr]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ R/2) hr (m+1)
  rw [div_pow,pow_add,pow_add]
  have hi := mul_le_mul_of_nonneg_right hD (show 0 ≤ R^m by positivity)
  rw [div_pow] at hs
  have hj := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(m+1))).mp hs
  rw [pow_succ R] at hj
  have he : 20^m*20^7*D*R^m ≤ r^m*r := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(m+1))
    rw [pow_add] at hi
    rw [pow_succ r] at hj
    linarith only [hi,hj]
  field_simp
  linarith only [he]

theorem tail (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hd : d ∈ Icc 2 3) (hd' : Deformation.Drift φ)
    (hc : Dilates (Optics.result A φ d))
    (S : Frame.Shell ν ceiling c) (hs : Screens u F floor) :
    Tail (Optics.result A φ d) d := by
  obtain ⟨H,hH,ht⟩ := tests hd
  obtain ⟨M,hM,he⟩ := bills h hd' S (by linarith only [hH] : 0 ≤ H)
  intro m
  obtain ⟨D,hD,R₀,h₀,hout⟩ := outside h A hM he hs (m+7)
  filter_upwards [eventually_ge_atTop (40*R₀),eventually_ge_atTop (20^(m+7)*D*2^(m+1))]
    with R hR hR'
  intro T hT hL y hy
  have hr : 1 ≤ R := by linarith only [hR,h₀]
  have hy' : y ≠ 0 := by
    intro h₀
    rw [h₀] at hy
    simp [radius] at hy
    linarith only [hy,hr]
  obtain ⟨p,z,hp,hz,hl,hw⟩ := far hc hT d hy'
  have hz' := div_le_div_of_nonneg_right (le_min hy hL) (by norm_num : (0:ℝ) ≤ 2) |>.trans hl
  have hh := ht _ (hr.trans hL) p hp.le
  have t : Check (density d (T^(1/d)) p) (logSize (T^(1/d)) p) H z :=
    ⟨hh 0 (by have := hr.trans hL; rw [show radius (0 : Point 2) = 0 by simp [radius]]; positivity),
      hh _ hz⟩
  have h₁ := hout (radius z/20) (by linarith only [hR,hz']) t
    (by linarith only [show radius z ≤ 2*‖z‖ from Collision.Ring.radius_le_two_norm z,norm_nonneg z])
    (fun _ hv => positive hd (hr.trans hL) hp.le
      (by linarith only [hv,hz,hr,hL]))
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (radius_pos hy') _),mul_comm,hw]
  exact (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (sqrt_nonneg _) _)).trans
    (tail_price D _ _ _ hr hz' hR' hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
