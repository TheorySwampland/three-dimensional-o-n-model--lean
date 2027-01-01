module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Receiver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Stretch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Both supporting disks eventually contain each point of the receiver. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace


open Stack.Portal (Rigid)
open Refined.Stack (Local stage probe)

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z : ℂ}


open Stack.Portal (residual)

theorem score_bound {m c o k : ℝ}
    (he : 1 ≤ E) (ho : o ∈ Icc (1:ℝ) 3)
    (hc : |c| = b) (hk : 1/(10*E) ≤ k)
    (hh : k*m = residual o g r c z)
    (hv : |Stack.level g r z| ≤ 2*b*|Stack.ordinate g r z|) :
    m ≤ 1000*E*b*|Stack.ordinate g r z| := by
  have hE := zero_lt_one.trans_le he
  have hb : 0 ≤ b := hc ▸ abs_nonneg _
  have hn := mul_nonneg hb (abs_nonneg (Stack.ordinate g r z))
  rcases le_or_gt m 0 with hm|hm
  · exact hm.trans (by positivity)
  let l := 2*o^2/(4+‖o • z‖^2)
  have hl : 0 ≤ l := by unfold l; positivity
  have hu : l ≤ 10 := by
    apply (div_le_iff₀ (by positivity : 0 < 4+‖o • z‖^2)).mpr
    linarith only [pow_le_pow_left₀ (zero_le_one.trans ho.1) ho.2 2,sq_nonneg ‖o • z‖]
  have hh' : k*m = l*(Stack.level g r z - 2*c*Stack.ordinate g r z) := by
    rwa [Stack.level,Stack.ordinate,dist_eq_norm]
  have hs : Stack.level g r z - 2*c*Stack.ordinate g r z ≤ 4*b*|Stack.ordinate g r z| := by
    have hi := neg_le_abs (c*Stack.ordinate g r z)
    rw [abs_mul,hc] at hi
    linarith only [hi,(abs_le.mp hv).2]
  have hm' : k*m ≤ 40*b*|Stack.ordinate g r z| := by
    rw [hh']
    linarith only [mul_le_mul_of_nonneg_left hs hl,mul_le_mul_of_nonneg_right hu hn]
  have ht := (div_le_iff₀ (by positivity : 0 < 10*E)).mp hk
  linarith only [mul_le_mul_of_nonneg_right ht hm.le,mul_le_mul_of_nonneg_left hm' hE.le,
    mul_nonneg hE.le hn]

namespace Charts

variable (h : Charts E C β θ a b U u s t ε g X Y Q T V M N)
include h


theorem caught {v c : ℝ} {f : ℝ → ℂ}
    (ht : ∀ r ∈ widths, physical θ Q r (f r) = x) (hx : ‖x‖ = 1)
    (hr : r ∈ widths) (hv : v ∈ widths) (hd : r+lag E b u ≤ v)
    (hz : f r ∈ probe g r b U) (hc : Allowed b c) (hh : |c| = b) :
    f v ∈ Stack.K g v c := by
  obtain ⟨ha,hb⟩ := h.probe_regular hr hz
  obtain ⟨hu,h₁,h₂⟩ := h.behind r hr _ hz
  have hlo := (h.probe_band hr hz).1
  rw [ht r hr] at ha hb h₂ hlo
  have hp := h.lower.trans_le h.range.1
  have hl := lag_gain h.large h.active hp (h.lower.trans_le hu) h₂ hd
  have hlt : r < v := by linarith only [hd,lag_pos h.large h.active hp]
  obtain ⟨F,hF,k,hk⟩ := h.normalized c hc 0 (Or.inl rfl)
  have he := regular_score h.toPacket.valid hx ha le_rfl (hF x hx)
  have eq (i : ℝ) (hi : i ∈ widths) :
      k i * (steep a θ g i * gap a x + F i x - x 2) =
        residual (orbit (θ,i)) g i c (f i) := by
    have H := (hk i hi).2 (f i)
    dsimp only at H
    rw [ht i hi,mul_zero,zero_mul,sub_zero] at H
    exact H

  have hm := score_bound h.large (Bow.Fan.zoom h.tilt hr) hh (hk r hr).1.1 (eq _ hr) h₁
  by_contra hn
  have hn' : 0 ≤ residual (orbit (θ,v)) g v c (f v) := by
    have hi := Stack.sites h.move h.wide hv
    rw [Stack.mem_K hi.pos hi.start,not_lt,Stack.level,Stack.ordinate,dist_eq_norm] at hn
    unfold Stack.Portal.residual
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hn)
  rw [← eq v hv] at hn'
  have he' := zero_lt_one.trans_le h.large
  have hy : ¬steep a θ g v * gap a x + F v x < x 2 :=
    fun hi => (mul_neg_of_pos_of_neg
      (lt_of_lt_of_le (by positivity) (hk v hv).1.1) (sub_neg.mpr hi)).not_ge hn'
  have hw := middle (h.toPacket.bounded hr) hlo (high he hv hy) (h.toPacket.bounded hv)
  linarith only [decrease h.toPacket.falling he hr hv hlt hb hw,hm,hl,hy]

end Charts

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
