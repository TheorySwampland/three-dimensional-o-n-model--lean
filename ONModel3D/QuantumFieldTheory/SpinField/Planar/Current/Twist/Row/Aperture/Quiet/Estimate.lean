module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Support
import Mathlib.Tactic.Linarith

/-! On an interval with a buffer of small deficits, a long-window
selection pays half the actual logarithmic increment. The fixed
loss at its two ends disappears on sufficiently long intervals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet

open Filter NonGaussian Budget Threshold StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X dyadic_upper)
open Retain.Record (Prepared)

variable {l : ℕ} {C H α : ℝ}
local notation "ν" => XY.freeState betaChi
local notation "χ" => dyadicLog (X betaChi)

theorem of_retention (hl : 4 ≤ l) (hC : ∀ n : ℕ, Region.price l (2^n) ≤ C)
    (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j))
    (hr : ∀ P : ℕ → Prop, Prepared ν (α/2) P →
      ∀ᶠ K : ℝ in atTop, ∀ᶠ k₀ : ℕ in atTop, ∃ (θ : ℝ) (J : ℕ),
        0 < θ ∧ θ + 1/(k₀:ℝ)^2 ≤ 1/1000000 ∧
        ∀ᶠ k : ℕ in atTop, Retain.Estimate P (α/2) (1/256) K θ k₀ k J) :
    Quiet := by
  by_contra hn
  obtain ⟨P,i,j,hP,hi,hj,hpoor,hgood⟩ := poor hα hα' hH hu hn
  obtain ⟨c,hc,hg⟩ := Scaling.Thermal.Length.Marked.Transfer.density hα (zero_lt_one.trans_le hH)
  obtain ⟨B,hB,_,hb⟩ := Completion.supported hl hc
  have hs (n : ℕ) : Completion.Supported l n B := by
    apply hb n
    rw [Scaling.Thermal.Length.Weak.level_sq ⟨betaChi_pos,le_rfl⟩]
    exact (hg Region.Sparse.critical n (hu n)).1
  obtain ⟨M,hM⟩ := frequent hα hH hu
  obtain ⟨K,hK,he⟩ := ((eventually_ge_atTop 2).and (hr P hP)).exists
  obtain ⟨k₀,hk₀,θ,J,hθ,hsm,hest⟩ := ((eventually_gt_atTop 0).and he).exists
  have hchoose := select (dyadic_upper ⟨betaChi_pos,le_rfl⟩) hM
    (by norm_num : (0:ℝ)<1/256) (by norm_num) (12*θ/Real.log 2)
  obtain ⟨k,hk,hcost,hpick⟩ := ((eventually_gt_atTop 0).and (hest.and hchoose)).exists
  obtain ⟨I,g,_,D,_,hpay⟩ := payment hl hB hC hK hk₀ hk (by norm_num : (1:ℝ)/256 ≤ 1)
    hθ (hsm.trans (by norm_num)) hcost
  obtain ⟨E,hsel⟩ := hpick k₀ J I g
  obtain ⟨n,hgn,hn⟩ := ((eventually_ge_atTop g).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (32*(D+E))))).exists
  have h₁ := hi n
  have h₂ := hj n
  have hij : i n+g ≤ j n := by omega
  obtain ⟨L,hL,hb',hc'⟩ := hsel (i n) (j n) hij
  have htest : ∀ b ∈ L, b.long = true ∧ i n+g ≤ b.u ∧ P b.v := by
    intro b h
    obtain ⟨ha,hu'⟩ := hb' b h
    have ht := hL.valid b h
    rw [Budget.Segment.Valid,ite_eq_left ha] at ht
    have hv := hL.bounded b h
    exact ⟨ha,hu',hgood n b.v (by omega) (by omega) ht.2⟩
  have hp := hpay _ _ (by omega) hij (hs (j n)) L hL htest
  have hlen : (j n:ℝ) = (i n:ℝ)+((n:ℝ)+1) := by exact_mod_cast h₂
  change 32 * (D+E) < (n:ℝ) at hn
  linarith only [hpoor n,hp,hc',hlen,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet
