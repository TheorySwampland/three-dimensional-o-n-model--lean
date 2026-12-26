module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Parameter
import Mathlib.Tactic

/-! Assembling an outcome-wise budget at every radius. The pointwise argument
uses the same experiment for the high- and low-frequency parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

open Domination (block cell card_cube Carried size_sq exists_cube_weight block_full)
open Compare (continuous_coordinate abs_coordinate_le response)

open Filter
open Upper (probability slack)
open scoped Topology
variable {u α L : ℝ}

def lowPrice (N : ℕ+) := 4*(4*Real.exp 4)^2 + 4*response N^2 + 4

private theorem lower_cost (N : ℕ+) {r z : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ p) (hh : 0 < h) (hh' : h ≤ p)
    (hr : r ≤ p) (hz : z ≤ p) (hc : 2*lowPrice N ≤ L) (hR : 0 < R) :
    4*(2*Real.exp 4*(h+s))^2 + 4*response N^2*r + 4*z ≤ L*p*R/2 := by
  have hv : (2*Real.exp 4*(h+s))^2 ≤ (4*Real.exp 4)^2*p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show p^2 ≤ p by nlinarith only [hp, hp']) (sq_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by
      linarith only [mul_le_mul_of_nonneg_left (add_le_add hh' hs') (Real.exp_pos 4).le]) _
  have hl : 0 ≤ L :=
    (show 0 ≤ 2*lowPrice N by unfold lowPrice; positivity).trans hc
  have ht := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hR : (1:ℝ) ≤ R)
    (mul_nonneg hl hp.le)
  unfold lowPrice at hc
  linarith only [hv, mul_le_mul_of_nonneg_right hc hp.le, ht, hz,
    mul_le_mul_of_nonneg_left hr (sq_nonneg (response N))]

theorem combine (hab : a ≠ b) (hC : 0 < C)
    (hν : Record.Regular (lattice β a b k s h) (readings hab) C (Record.ripple N k h))
    (hp : 0 < p) (hp' : p ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ p) (hh : 0 < h) (hh' : h ≤ p)
    (hr : Record.ripple N k h ≤ p)
    (hfit : ∀ {R : ℕ}, p*(R:ℝ)^2 ≤ 1 → R ≤ 2^(k+2))
    (hD : 0 < D) (he : Estimate hab β 0.000001 D)
    (hd : 2*D ≤ L) (hc : 2*lowPrice N ≤ L)
    (hu : 2*D*p^(1-(0.000001:ℝ)) ≤ L*p)
    (hz : Real.exp (-(L/(32*lowVariance N C))) ≤ p)
    {Q : (Λ → Bool) → History Λ N} (hQ : Reads a b Q) :
    Rank.Input p L (dyadicAction β a b k s h)
      (fun ω σ => transverse hab (dyadicAction β a b k s h) (Q ω σ) σ) := by
  intro R hR hR'
  let H := dyadicAction β a b k s h
  have hH : Continuous H := continuous_dyadicAction β a b k s h
  obtain ⟨e,het,_,hem,heb⟩ := he hs hs' hh hh' hp hp' hr hR hR' hQ
  let F := blockExcess (k := k) b R (L/R)
  have hF : Continuous F := continuous_blockExcess b R _
  let w (ω : Λ → Bool) (σ : Config Λ N) := look hab H F (Q ω σ) σ
  have hw (ω) : Tame (w ω) :=
    Precise.tame_levels (f := fun S => look hab H F S) (hQ ω).2.1
      (fun _ => Record.continuous_look hab hH hF)
  have hm : Variance.chance p H w = mean H F :=
    Variance.chance_const (fun ω => Record.mean_adapted hab hH hF (hQ ω).1 (hQ ω).2.1) rfl
  refine ⟨fun ω σ => e ω σ + w ω σ, fun ω => (het ω).add (hw ω), ?_, fun ω σ => ?_⟩
  · rw [Variance.chance_add hH het hw, hm]
    have hl := (mean_blockExcess hab hC hν hs (hs'.trans hp') hh.le (hh'.trans hp') hR
      (hfit hR') (show 0 ≤ L by linarith only [hd,hD])).trans
      (mul_le_mul_of_nonneg_right (lower_cost N hp hp' hs hs' hh hh' hr hz hc hR)
        (Nat.cast_nonneg _))
    refine (add_le_add hem hl).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ V*R by positivity)]
  refine ⟨e ω σ, ?_, ?_⟩
  · intro I _ P hP
    exact Bound.mono (heb ω σ)
      (mul_le_mul_of_nonneg_right (by linarith only [hd,hD] : D ≤ L) (sq_nonneg _)) le_rfl P hP
  rw [add_sub_cancel_left]
  exact lowTail_le hab hH (Q ω σ) σ R (L/R)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
