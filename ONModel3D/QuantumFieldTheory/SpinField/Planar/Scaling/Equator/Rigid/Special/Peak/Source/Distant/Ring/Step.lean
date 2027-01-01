module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Ring.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The guard supplies the reciprocal volume. A band transfer thus
retains the local dose after opening a larger scalar hole. -/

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

theorem ring_step (h : Allow F.ν B C) (ht : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hl : 1 ≤ F.ρ * exp F.t) (hm : F.ρ + exp (-F.t) ≤ u/2)
    (hf : PositiveSource f B) (hb : 1 ≤ B) (hd : d ∈ Ioc (0:ℝ) 1) (hr : 1 ≤ R)
    (hx : d*R^3 ≤ 1) (hs : ∀ y, dist y (F.position z) ≤ R/10^5 → f y ≤ d)
    (hu : 0 < u) (hv : v ∈ Icc u (2*u)) (he : v ≤ R/10^8)
    (hw : Guard F u F.A E) (hp : Price.Rate K) (hc : 1 ≤ C) :
    Paid (F.region z v) (F.site f)
      (F.mask u z f (shift z F.A) - F.mask v z f (shift z F.A)) (K*E*C*d) := by
  let q : Hole := ⟨z,Count.inner (exp F.t) u,F.A,hw.1,hw.2.1,hw.2.2.1⟩
  have hq := Tail.Band.fits hm hu q rfl
  have hn := hq.mono hv.1
  have hi := hq.band_covers hu hv.1 f
  have hg := (hf.band F z hu hv.1).toCompactSource
  have hz := (Frame.covered_weight hρ.1 hg).sub
    (show IsBoundedObservable (1 : Observable) from .of_continuous continuous_const)
  rw [Frame.mask_difference hρ.1 hf]
  refine Frame.mask_restore hρ.1 hf (Frame.covers_removed hρ.1 hl
    (by linarith only [hu,hm,hv.1,exp_pos (-F.t)] : F.ρ ≤ v) _ _) ?_
  have hh := hp.paid q (hn.inside hρ.1) (Frame.site_nonneg hρ.1 (hf.blank F v z).nonneg)
    (hn.blank_zero hρ.1 (hu.trans_le hv.1)) hz
    (fun _ _ h => congrArg (· - 1) (hi.weight_support hρ.1 hg.integrable h))
    (fun D hD => window h ht hρ hf hb hd hr hx hs hu hv he
      (hi.mono (Finset.sdiff_subset_sdiff hD q.core_subset)))
  have hk : q.charge*(max 1 u)^3 ≤ E := hw.2.2.2
  have ha := hp.pos
  have hd' := hd.1
  have hc' := zero_lt_one.trans_le hc
  refine hh.mono ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha.le) hc'.le) hd'.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
