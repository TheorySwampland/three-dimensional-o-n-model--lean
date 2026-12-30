module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Sensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reading at the pole for a source cut off at a finite radius. It has
a second-order expansion in the curvature whose cubic error costs a
fixed power of the radius, uniformly over the lattice lengths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point radius)
open Sphere
open Sphere.Probe (transverse mean)
open Sphere.Barrier.Taylor (Local Expansion)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {s t R L : ℝ}

/-- Taylor expansion at a finite radius, with a polynomial cost in the radius. -/
theorem compact_reading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ) {R : ℝ} (hR : 0 < R), 1 ≤ R →
      (∀ l ∈ Icc 0 (log 2), Steady ν (t+l)) → ∃ a b c : ℝ, ∀ {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1),
        s*R^2 ≤ 1 → |mean (actual ν S t) (front hν t hs.1.le hR) (cap hν t hs.1.le) -
          (a+b*s+c*s^2)| ≤ K*R^72*s^3 := by
  obtain ⟨L,hL,hb⟩ := budget hν hS
  obtain ⟨C,hC,hq⟩ := front_jet hν
  obtain ⟨D,hD,hf⟩ := cap_jet hν
  obtain ⟨K,hK,h⟩ := Sphere.Barrier.Taylor.estimate
  have hL' := zero_lt_one.trans_le hL
  have hC' := zero_lt_one.trans_le hC
  have hD' := zero_lt_one.trans_le hD
  refine ⟨K*(L*(C*D))^8,by positivity,?_⟩
  intro t R hR h₁ hst
  obtain ⟨u₁,u₂,hu⟩ := hq t hR h₁
  obtain ⟨f₀,f₁,f₂,hfx⟩ := hf t
  let M := actual ν S t
  let q := front hν t le_rfl hR
  refine ⟨mean M q f₀,Sphere.Barrier.Taylor.slope M q f₀ f₁ u₁,
    Sphere.Barrier.Taylor.quadratic M q f₀ f₁ f₂ u₁ u₂,?_⟩
  intro s hs hsR
  let v := front hν t hs.1.le hR
  have hR6 : 1 ≤ R^6 := one_le_pow₀ h₁
  let B := C*D*R^6
  have hB : 0 < B := by positivity
  have hCB : C*R^6 ≤ B := by
    dsimp only [B]
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) hD
  have hDB : D ≤ B := by
    dsimp only [B]
    rw [mul_comm C D,mul_assoc]
    exact le_mul_of_one_le_right hD'.le (one_le_mul_of_one_le_of_one_le hC hR6)
  have hB₁ : 1 ≤ B := hD.trans hDB
  have hqx (x : Point 2) : q x ≤ 1 := (front_le hν le_rfl hR t x).trans_eq (by
    rw [chord,zero_mul,zero_div,add_zero,gain_one])
  have hvq (x : Point 2) : v x ≤ q x := by
    by_cases hx : 2*R ≤ radius x
    · dsimp only [v,q]
      rw [front_zero hν hs.1.le hR t hx,front_zero hν le_rfl hR t hx]
    · have hr := pow_le_pow_left₀ (show 0 ≤ radius x from sqrt_nonneg _) (not_le.mp hx).le 2
      have hc : chord s x ≤ 2 := by
        have := mul_le_mul_of_nonneg_left hr hs.1.le
        rw [chord]
        linarith only [this,hsR,show s*(2*R)^2 = 4*(s*R^2) by ring]
      have hg := gain_anti hν hst (a := 1) ⟨le_rfl,by rw [exp_log two_pos]; norm_num⟩
        ⟨chord_ge hs.1.le x,by rw [exp_log two_pos]; exact hc⟩ (chord_ge hs.1.le x)
      dsimp only [v,q]
      rw [front_apply,front_apply]
      refine mul_le_mul_of_nonneg_right ?_ (smoothTransition.nonneg _)
      rw [show chord 0 x = 1 by rw [chord,zero_mul,zero_div,add_zero]]
      exact hg
  have hvn (x : Point 2) : 0 ≤ v x := (front_window hν hs.1.le hR t).2 x
  have hqn (x : Point 2) : 0 ≤ q x := (front_window hν le_rfl hR t).2 x
  have hfar (w : ℝ) (hw : 0 ≤ w) (x : Point 2) (hx : 2*R < ‖x‖) : front hν t hw hR x = 0 :=
    front_zero hν hw hR t (hx.le.trans (Collision.norm_le_radius x))
  have hw : Collision.Window (q-v) := ⟨(front_window hν le_rfl hR t).1.sub (front_window hν hs.1.le hR t).1,
    fun x => sub_nonneg.mpr (hvq x)⟩
  have hjet := (hu hs.1.le hsR).mono hs.1.le hCB
  have hsen := (hfx hs.1.le hs.2 h₁).mono hs.1.le hDB
  have hD₁ : 1 ≤ L*R^3*B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ h₁)) hB₁
  have hseg (w : ℝ) (hw' : w ∈ Icc (-1:ℝ) 0) : Collision.Window (q+w • (q-v)) ∧ Local R B (q+w • (q-v)) ∧
      1 ≤ Probe.partition M (q+w • (q-v)) := by
    have he (x : Point 2) : (q+w • (q-v)) x = (1+w)*q x + (-w)*v x := by
      change q x + w*(q x - v x) = _
      ring
    have h₀ : 0 ≤ 1+w := by linarith only [hw'.1]
    have h₂ : 0 ≤ -w := by linarith only [hw'.2]
    have hn (x : Point 2) : 0 ≤ (q+w • (q-v)) x := by
      rw [he]
      exact add_nonneg (mul_nonneg h₀ (hqn x)) (mul_nonneg h₂ (hvn x))
    have hwin : Collision.Window (q+w • (q-v)) :=
      ⟨(front_window hν le_rfl hR t).1.add hw.1.smul_left,hn⟩
    refine ⟨hwin,⟨fun x hx => ?_,fun x => ?_⟩,partition_ge hν hS t hwin⟩
    · rw [he,hfar 0 le_rfl x hx,hfar s hs.1.le x hx,mul_zero,mul_zero,add_zero]
    · rw [abs_of_nonneg (hn x),he]
      have e₁ := mul_le_mul_of_nonneg_left (hqx x) h₀
      have e₂ := mul_le_mul_of_nonneg_left ((hvq x).trans (hqx x)) h₂
      linarith only [e₁,e₂,hB₁]
  have he := h (q := q) (actual_regular hν hS t) (hb t h₁) hR hB hD₁ hs
    (cap_window hν hs.1.le t) hw hsen hjet hseg
  rw [sub_sub_cancel] at he
  exact he.trans_eq (by dsimp only [B]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
