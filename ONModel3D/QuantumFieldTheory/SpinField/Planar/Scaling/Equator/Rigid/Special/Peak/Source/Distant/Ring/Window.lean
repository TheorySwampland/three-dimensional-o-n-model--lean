module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Ring.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A band in a dilute neighborhood is paid for with its local
amplitude times its volume, regardless of the field elsewhere. -/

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

theorem window (h : Allow F.ν B C) (ht : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hf : PositiveSource f B) (hb : 1 ≤ B) (hd : d ∈ Ioc (0:ℝ) 1) (hr : 1 ≤ R)
    (hx : d*R^3 ≤ 1) (hs : ∀ y, dist y (F.position z) ≤ R/10^5 → f y ≤ d)
    (hu : 0 < u) (hv : v ∈ Icc u (2*u)) (he : v ≤ R/10^8)
    {D : Finset Site} (hD : F.CoversField (F.band u v z f) D) :
    Price.mean D (F.site (F.blank v z f)) (fun τ => |F.weight (F.band u v z f) τ - 1|) ≤
      C * ((max 1 u)^3 * d) := by
  have hg := hf.band F z hu hv.1
  have hp := hd.1
  have hi : max 1 u ≤ R := max_le hr (by linarith only [he,hv.1,hr])
  have hj : (max 1 u)^3 * d ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi _) hp.le).trans hx
  refine h rfl ht hρ (hf.blank F v z) hg.toCompactSource hg.nonneg _ (le_max_left ..)
    _ ⟨by positivity,hj⟩ ?_ z (fun y hy => (Tail.Band.placement hu hv _ _ _ y hy).2.trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))) D hD
  intro y
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hb)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hy : F.band u v z f y = 0
  · rw [hy]; exact hp.le
  exact (Tail.Band.upper hf F z u v y).trans (hs _ (by
    linarith only [he,hv.1,hu,(Tail.Band.placement hu hv _ _ _ y hy).2]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
