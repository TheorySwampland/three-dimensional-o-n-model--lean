module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Ring.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Accumulate the positive exponents outward. The factor in the
last aperture depends only on the desired exponent and fixed wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Stress.Fixed Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

open Tail.Band (Guard Allow)
variable {R U N τ δ : ℝ}

def ringCost (K C U b δ : ℝ) := K * fee C b * U * dyadicCost δ

theorem enlarge (hp : Primitive F.ν F.V (exp F.t) M τ C q a F.A)
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : exp (-(τ*M)) ≤ b/64)
    (ht : 5 ≤ b/64*exp F.t) (ha : 0 < a) (hc : 0 ≤ C)
    (hq : q ∈ Icc 0 δ) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (h : Allow F.ν B U) (ht' : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hL : 1 ≤ F.ρ * exp F.t) (hm : F.ρ + exp (-F.t) ≤ b/2)
    (hf : PositiveSource f B) (hB : 1 ≤ B) (hd : d ∈ Ioc (0:ℝ) 1)
    (hr : 10^8 ≤ R) (he : R/10^8 ≤ exp (τ*M))
    (hx : d*R^3 ≤ 1) (hs : ∀ y, dist y (F.position z) ≤ R/10^5 → f y ≤ d)
    (hk : Price.Rate K) (hU : 1 ≤ U) :
    Paid (F.region z (R/10^8)) (F.site f)
      (F.mask b z f (shift z F.A) - F.mask (R/10^8) z f (shift z F.A))
      (ringCost K C U b δ * a * d * R^δ) := by
  have h₀ := hk.pos
  have h₁ := zero_lt_one.trans_le hU
  have h₂ := hb.1
  have h₃ : 0 ≤ fee C b := by unfold fee; positivity
  have h₄ := hd.1
  have hR : 1 ≤ R := by linarith only [hr]
  have hw : b ≤ R/10^8 := hb.2.trans ((one_le_div (by norm_num : (0:ℝ) < 10^8)).mpr hr)
  let J := K * fee C b * U * a * d
  have hJ : 0 ≤ J := by unfold J; positivity
  refine (Paid.dyadic hb.1 hw hδ.1 hJ (fun u => F.mask u z f (shift z F.A)) ?_).mono ?_
  · intro u v hu huv hv hV
    have hg := guard hp hb hl ht ha hc hq hδ hu ((huv.trans hv).trans he)
    have hu' := h₂.trans_le hu
    have hy := ring_step h ht' hρ hL (by linarith only [hu,hm] : F.ρ + exp (-F.t) ≤ u/2)
      hf hB hd hR hx hs hu' ⟨huv,hV⟩ hv hg hk hU
    refine (hy.extend (F.region_mono z hv)).mono ?_
    exact le_trans (le_of_eq (by unfold J; ring))
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hu'.le huv hδ.1.le) hJ)
  have hp' := zero_le_one.trans (dyadicCost_ge hδ.1)
  refine (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (h₂.trans_le hw).le (by linarith only [hR] : R/10^8 ≤ R) hδ.1.le)
    (mul_nonneg hJ hp')).trans_eq ?_
  unfold J ringCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
