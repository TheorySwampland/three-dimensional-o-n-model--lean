module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Forecast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalization error carries both the local dose and the small-ball volume gain. -/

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


theorem price (hw : l ≤ w) (hw' : w ≤ R) {D : Finset Site} (hD : F.region 0 w ⊆ D) :
    Price.mean D (F.site (F.blank w 0 f)) (fun τ => |F.weight (F.removed w 0 f) τ-1|) ≤
      allowance P d R L * expense (8*w) := by
  have hp := h.ready.positive.trans_le hw
  have hs := h.ready.smooth
  have hl := (h.ready.radius.trans h.ready.room).trans hw
  have he := h.source.removed F w 0
  have ha := h.source.blank F w 0
  rcases le_total (8*w) 1 with hv|hv
  · obtain ⟨g,hg⟩ := h.trial
    have ht := h.ready.extend hw hv
    have hh := ht.segment le_rfl le_rfl ht.small
    have hm := Frame.covers_removed hs ht.large hl 0 g
    have hi := P.field.window rfl hs ⟨by linarith only [hp],hv⟩
      (by linarith only [hh.large]) hh.local_size ha (hg.trial.removed F w 0) hm (hm.mono hD)
    have hx := Source.Distant.exponential hi h.size
    have hy : F.field (F.removed w 0 f) = d • F.field (F.removed w 0 g) := by
      rw [hg.removed hp (by linarith only [hv,hp])]
      funext τ
      simp only [Frame.field,Pi.smul_apply,smul_eq_mul,mul_assoc,MeasureTheory.integral_const_mul]
    rw [← hy] at hx
    refine hx.increment.trans ?_
    rw [mul_right_comm d]
    exact mul_le_mul_of_nonneg_right h.small_charge (by unfold expense; positivity)

  have hd := h.size.1
  have hu : d*(8*w)^3 ≤ 1 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hw'] : 8*w ≤ 8*R) 3) hd.le).trans h.volume
  have hh (x) (hx : F.removed w 0 f x ≠ 0) : ‖x‖ ≤ 4*w := by
    by_contra! h₀
    exact hx (by rw [Frame.removed,position_zero,sub_zero,cut_zero hp h₀.le,mul_zero])
  refine le_trans ?_ (h.volume_charge hp hw')
  refine h.large rfl h.ready.time h.compact ha he.toCompactSource he.nonneg (8*w) hv _
    ⟨by positivity,hu⟩ ?_ 0 (fun x hx => by rw [position_zero,dist_zero_right]; linarith only [hh x hx,hp]) _
    ((Frame.covers_removed hs h.ready.large hl 0 f).mono hD)
  intro x
  have hx : F.removed w 0 f x ≤ d := by
    by_cases h₀ : F.removed w 0 f x = 0
    · exact h₀.trans_le hd.le
    exact (mul_le_of_le_one_right (h.source.range x).1 (cut_mem _ _).2).trans
      (h.near _ (by linarith only [hh x h₀,hw']))
  rw [mul_comm ((8*w)^3)]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) h.height)

theorem deviation (hw : l ≤ w) (hw' : w ≤ R) :
    |F.mean f (F.decrement (F.removed w 0 f))| ≤
      allowance P d R L * expense (8*w) := by
  let Y := F.weight (F.removed w 0 f) - 1
  have hs := h.ready.smooth
  have hv := h.source.removed F w 0
  have hc := covers_removed hs h.ready.large ((h.ready.radius.trans h.ready.room).trans hw) 0 f
  have hy : Paid (F.region 0 w) (F.site (F.blank w 0 f)) Y (allowance P d R L * expense (8*w)) :=
    Paid.direct ((covered_weight hs hv.toCompactSource).sub (.of_continuous continuous_const))
      (fun _ _ e => congrArg (· - 1) (hc.weight_support hs hv.integrable e))
      (fun _ he => h.price hw hw' he)
  have he := (mask_restore hs h.source hc hy).neg
  have hi : -F.mask w 0 f Y = F.decrement (F.removed w 0 f) := by
    funext τ
    have hn : F.field (-F.removed w 0 f) τ = -F.field (F.removed w 0 f) τ := by
      simp only [Frame.field,Pi.neg_apply,neg_mul,MeasureTheory.integral_neg]
    simp only [Frame.mask,Y,Pi.neg_apply,Pi.mul_apply,Pi.sub_apply,
      Frame.weight,hn,Frame.decrement,sub_mul,one_mul,← exp_add,add_neg_cancel,exp_zero]
    ring
  rw [hi] at he
  exact paid_mean P.free hs h.source.toCompactSource h.source.nonneg he

end Local
end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
