module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Spatial.Pullback
import Mathlib.Tactic.Ring

/-! Combine the path integral and the endpoint adjustment.
Only the compact active set contributes to the spatial loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion
open Source.Lattice (Window direction outer)
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Spatial

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {A n C H : ℝ} {K : Set (Point 2)}

open Source.Lattice (ungated)

def Pointwise (F : Frame) (w : Window) (n t s h H : ℝ) :=
  ∀ x, Source.Cap.window n (atPoint s x) ≠ 0 →
    |outer t s n x 0 * (row F w t s h x 1 - row F w t s h x 0 - carried F w t s h x)| ≤ H

theorem integrated (hs : 0 < s) (hk : IsCompact K) (he : covers K n s)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hn : 0 ≤ n) (hh : 0 < h) (hd : h ≤ exp (-n))
    (h₀ : ready F w A n t s h 0) (h₁ : ready F w A n t s h 1)
    (hH : 0 ≤ H) (hp : Pointwise F w n t s h H) :
    |tested F w n t s h 1 - tested F w n t s h 0 - ungated F w t s n h| ≤
      H*volume.real K := by
  obtain ⟨hi,hj⟩ := interchange t hs hk he hν hρ hA hf hn hh hd
  have h₀' := (row_integrable hs ⟨le_rfl,zero_le_one⟩ hn hd h₀).integrableOn (s := K)
  have h₁' := (row_integrable hs ⟨zero_le_one,le_rfl⟩ hn hd h₁).integrableOn (s := K)
  rw [tested_on F w t 1 h he,tested_on F w t 0 h he,hj,← integral_sub h₁' h₀',
    ← integral_sub (Integrable.sub' h₁' h₀') hi,← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const hk.measure_lt_top fun x _ => ?_
  rw [Real.norm_eq_abs,outer_fixed t n hs x zero_le_one,← mul_sub,← mul_sub]
  by_cases hx : Source.Cap.window n (atPoint s x) = 0
  · simpa only [outer,hx,zero_mul,abs_zero] using hH
  exact hp x hx

theorem exchange (hs : 0 < s) (hk : IsCompact K) (he : covers K n s)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hn : 0 ≤ n) (hh : 0 < h) (hd : h ≤ exp (-n))
    (h₀ : ready F w A n t s h 0) (h₁ : ready F w A n t s h 1)
    (hH : 0 ≤ H) (hp : Pointwise F w n t s h H) (hc : 1 ≤ C) (hu : UniformForm C) :
    |(∫ x, Source.Cap.window n (atPoint s x) * left F w t s x) -
      (∫ x, Source.Cap.window n (atPoint s x) * Seam.k F w (shiftTime t s x) s x) -
      ungated F w t s n h| ≤ H*volume.real K + 2*(Approx.loss C*A^7*√h) := by
  have ht := integrated hs hk he hν hρ hA hf hn hh hd h₀ h₁ hH hp
  have ha := error hs ⟨le_rfl,zero_le_one⟩ hn hd hc hu h₀
  have hb := error hs ⟨zero_le_one,le_rfl⟩ hn hd hc hu h₁
  rw [← finish F w n t hs,← start F w n t hs]
  have he : ∀ a b c d e : ℝ, c-d-e = (a-b-e) + ((b-d)-(a-c)) :=
    fun _ _ _ _ _ => by ring
  rw [he (tested F w n t s h 1) (tested F w n t s h 0),two_mul]
  exact (abs_add_le ..).trans (add_le_add ht ((abs_sub ..).trans (add_le_add ha hb)))

end Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
