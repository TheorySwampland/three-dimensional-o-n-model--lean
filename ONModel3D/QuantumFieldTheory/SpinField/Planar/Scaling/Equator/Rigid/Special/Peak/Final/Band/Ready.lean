module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single exponential allowance covers every geometric
input to the fixed-spacing diagonal estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Stress.Fixed Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero)
open Source.Lattice (Window)
open Source.Insertion (point_bounded point_le drive driveTest)
open Continuity (Bounded Supported)

variable {F : Frame} {w : Window}
    {m E A G B H : ℝ} {p : Chart} {y z : Point 2}

theorem separation (h : p.Price E) (ha : E ≤ A)
    {r : ℝ} (hr : 0 < r) (hl : 100*A^3*r ≤ 1) (hd : ‖y-z‖ ≤ 12*r*A) :
    E*‖y-z‖ ≤ 1 ∧ ‖y-z‖ ≤ 1 := by
  have hi := h.one.trans ha
  have hp := zero_lt_one.trans_le hi
  have hh := pow_le_pow_right₀ hi (show 2 ≤ (3:ℕ) by decide)
  have h₁ := mul_le_mul ha hd (norm_nonneg _) hp.le
  have he : E*‖y-z‖ ≤ 1 := by
    linarith only [hl,h₁,mul_le_mul_of_nonneg_right hh hr.le,mul_pos (sq_pos_of_pos hp) hr]
  exact ⟨he,(le_mul_of_one_le_left (norm_nonneg _) h.one).trans he⟩

theorem close (h : p.Price (exp m)) (hb : Optics.Constants F.ν B)
    (hw : 1 ≤ w.f) (hG : 0 ≤ G) (hg : SingleControl F w p.s m G)
    (hu : 0 < w.u) (ha : exp m ≤ A) (hc : price B G (exp m) ≤ A)
    {r : ℝ} (hr : 0 < r) (hl : 100*A^3*r ≤ 1) (hd : ‖y-z‖ ≤ 12*r*A) :
    Pair A (√‖y-z‖)
      (Spatial.body F w p.n p.t p.s p.u y z) (Spatial.body F w p.n p.t p.s p.u z z) := by
  obtain ⟨ht,he⟩ := separation h ha hr hl hd
  have hh := zero_le_one.trans (h.one.trans ha)
  by_cases hy : Spatial.body F w p.n p.t p.s p.u y z = 0
  · by_cases hz : Spatial.body F w p.n p.t p.s p.u z z = 0
    · rw [hy,hz]
      exact ⟨by rwa [abs_zero],by rwa [abs_zero],by
        rw [sub_zero,abs_zero]; exact mul_nonneg hh (sqrt_nonneg _)⟩
    have hv := p.active_body hz
    have h₁ := p.nearby hv he
    have h₂ := p.nearby (y := z) hv (by simp)
    have h₃ := h.distance (z := z) hv (by simp)
    exact (comparison h hb hw hG hg hu h₁ h₂ h₃ he).mono hc (sqrt_nonneg _)
  have hv := p.active_body hy
  have h₁ := p.nearby (y := y) hv (by simp)
  have h₂ := p.nearby (y := z) hv (by rwa [norm_sub_rev])
  exact (comparison h hb hw hG hg hu h₁ h₂ (h.distance hv ht) he).mono hc (sqrt_nonneg _)

theorem ready (h : p.Price (exp m)) (hb : Optics.Constants F.ν B)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hw : 1 ≤ w.f)
    (hG : 0 ≤ G) (hg : SingleControl F w p.s m G)
    (hu : 0 < w.u) (ha : exp m ≤ A) (hc : price B G (exp m) ≤ A)
    {r : ℝ} (hr : 0 < r) (hl : 100*A^3*r ≤ 1) :
    Spatial.ready F w A p.n p.t p.s r p.u := by
  have hi {y z : Point 2} (hd : ‖y-z‖ ≤ 12*r*A) := close h hb hw hG hg hu ha hc hr hl hd
  refine ⟨h.one.trans ha,hl,hr,p.continuous_kernel hb.free hρ hA (zero_lt_one.trans_le hw),
    p.continuous_breadth,p.continuous_shear r,fun _ => breadth_pos p.t p.pos _ p.path.1,
    fun _ => skew_bound _ p.path hr.le,?_,?_,?_,?_,fun _ _ hd => (hi hd).left,
    fun _ _ hd => (hi hd).change⟩
  · intro y z hy
    exact (p.band (p.active_body hy)).2.trans (by linarith only [h.room,ha,sq_nonneg p.R])
  · intro y hy
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
      ((h.width.value y (p.in_domain hy)).trans ha))
  · intro y hy
    refine (inv_le_iff_one_le_mul₀ (breadth_pos p.t p.pos _ p.path.1)).mp ?_
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
      ((h.inverse.value y (p.in_domain hy)).trans ha))
  intro y hy z hz
  exact (Real.norm_eq_abs _).ge.trans ((h.width.slope _ (p.in_domain hy) _ (p.in_domain hz)).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
