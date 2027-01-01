module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Estimate the outer-shell cost uniformly across the crossover at unit length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub mass_pos)
open Frame.Shell (δ)

namespace Transport

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p : Hole} {U R L A Q s : ℝ} {X : Observable}


namespace Local

variable (h : Local F P f l R d L)
include h


theorem band {D : Finset Site} (hy : F.Fits p u) (hz : p.x = 0)
    (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ R) (hD : F.region p.x v ⊆ D) :
    Price.mean (D \ p.core) (F.site (F.blank v p.x f))
      (fun τ => |F.weight (F.band u v p.x f) τ - 1|) ≤
        allowance P d R L * expense (8*v) := by
  have hp := h.ready.positive.trans_le hu
  have hq := hp.trans_le huv
  rcases le_total (8*v) 1 with hs|hs
  · obtain ⟨g,hg⟩ := h.trial
    have he : Dose F p.x f g B 1 d := by rw [hz]; exact hg
    have ht := he.price hy hp huv (by linarith only [hq,hs])
      (h.ready.extend (hu.trans huv) hs) hD
    refine ht.increment.trans ?_
    rw [mul_right_comm d]
    exact mul_le_mul_of_nonneg_right h.small_charge (by unfold expense; positivity)
  have hf := h.source.band F p.x hp huv
  have hd := h.size.1
  have ht : d*(8*v)^3 ≤ 1 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hv] : 8*v ≤ 8*R) 3) hd.le).trans h.volume
  have hh (x) (hx : F.band u v p.x f x ≠ 0) : dist x (F.position p.x) ≤ 4*v :=
    (lt_of_not_ge fun he => hx (Frame.band_zero hp huv (Or.inr he))).le
  refine le_trans ?_ (h.volume_charge hq hv)
  refine h.large rfl h.ready.time h.compact (h.source.blank F v p.x)
    hf.toCompactSource hf.nonneg (8*v) hs _ ⟨by positivity,ht⟩ ?_ p.x
    (fun x hx => by linarith only [hh x hx,hq]) _
    ((hy.band_covers hp huv f).mono (Finset.sdiff_subset_sdiff hD p.core_subset))
  intro x
  have he : F.band u v p.x f x ≤ d := by
    by_cases hx : F.band u v p.x f x = 0
    · exact hx.trans_le hd.le
    have hy' := hh x hx
    rw [hz,position_zero,dist_zero_right] at hy'
    exact (Source.Tail.Band.upper h.source F p.x u v x).trans
      (h.near _ (by linarith only [hy',hv]))
  rw [mul_comm ((8*v)^3)]
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) h.height)

theorem step (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ R)
    (hn : 5 ≤ Count.inner (exp F.t) u)
    (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) u) : Set Site)) :
    Paid (F.region 0 v) (F.site f)
      (F.mask u 0 f X - F.mask v 0 f X)
      (P.A * prediction X (Count.inner (exp F.t) u) *
        (allowance P d R L * expense (8*v))) := by
  let q : Hole := ⟨0,Count.inner (exp F.t) u,X,hn,hx,hs⟩
  have hp := h.ready.positive.trans_le hu
  have he := Source.Tail.Band.fits (h.ready.resolution.trans
    (by linarith only [hu] : l/2 ≤ u/2)) hp q rfl
  have hg := he.mono huv
  have hw := he.band_covers hp huv f
  have ht := (h.source.band F q.x hp huv).toCompactSource
  have ha := h.ready.smooth
  have hb := (Frame.covered_weight ha ht).sub
    (show IsBoundedObservable (1 : Observable) from .of_continuous continuous_const)
  rw [Frame.mask_difference ha h.source]
  refine Frame.mask_restore ha h.source (Frame.covers_removed ha h.ready.large
    (by linarith only [h.ready.radius,h.ready.room,hu,huv] : F.ρ ≤ v) _ _) ?_
  have hl := P.wall.paid q (hg.inside ha) (Frame.site_nonneg ha (h.source.blank F v q.x).nonneg)
    (hg.blank_zero ha (hp.trans_le huv)) hb
    (fun _ _ e => congrArg (· - 1) (hw.weight_support ha ht.integrable e))
    (fun _ hD => h.band he rfl hu huv hv hD)
  have hv₀ : q.value = X := by change shift 0 X = X; rw [shift_zero]
  rw [hv₀] at hl
  exact hl

end Local
end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
