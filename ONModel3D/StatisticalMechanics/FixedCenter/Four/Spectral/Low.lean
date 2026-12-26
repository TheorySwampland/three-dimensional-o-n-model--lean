module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Center
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Mean
import Mathlib.Tactic

/-! Low-frequency diagonal tails through Jensen's inequality and the block moment
estimate. The cost is a continuous function of a fixed observation record. -/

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

theorem transverse_diag [DecidableEq T] (hab : a ≠ b) {H : Config T N → ℝ}
    (hH : Continuous H) (S : Finset (Vertex T)) (σ : Config T N) (i : T) :
    transverse hab H S σ i i ≤ 1 := by
  refine (observed hab hH S σ).le_const ((continuous_tip b i).mul (continuous_tip b i))
    fun τ => ?_
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_coordinate_le (τ (.inr i)) b) 2
  rw [sq_abs, one_pow, sq] at he
  exact he

theorem low_eq (hab : a ≠ b) {H : Config Λ N → ℝ} (hH : Continuous H)
    (S : Finset (Vertex Λ)) (σ : Config Λ N) (R : ℕ) (i : Λ) :
    Rank.low (transverse hab H S σ) (difference R) i =
      look hab H (fun τ => (block R (fun y => tip b y τ) i)^2) S σ := by
  let E := observed hab hH S σ
  have he : (1 - difference R : Matrix Λ Λ ℝ) =
      Matrix.of (Record.share R) := by
    ext x y
    simp [Matrix.one_apply, difference, Record.defect, eq_comm]
  rw [Rank.low, he]
  have hf := gram_form E (continuous_tip b) (Record.share R i)
  simp only [Record.sum_share] at hf
  refine Eq.trans ?_ hf
  change (Matrix.of (Record.share (k := k) R) * gram E (tip b) * (Matrix.of (Record.share (k := k) R))ᵀ) i i = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

def blockExcess (b : Fin N) (R : ℕ) (v : ℝ) (τ : Config Λ N) : ℝ :=
  ∑ i, max ((block R (fun y => tip b y τ) i)^2 - v) 0

theorem continuous_blockExcess (b : Fin N) (R : ℕ) (v : ℝ) :
    Continuous (blockExcess (k := k) b R v) :=
  continuous_finsetSum _ fun i _ =>
    (((continuous_average (continuous_tip b) R i).pow 2).sub continuous_const).max continuous_const

theorem lowTail_le (hab : a ≠ b) {H : Config Λ N → ℝ} (hH : Continuous H)
    (S : Finset (Vertex Λ)) (σ : Config Λ N) (R : ℕ) (v : ℝ) :
    Rank.lowTail (transverse hab H S σ) (difference R) v ≤
      look hab H (blockExcess b R v) S σ := by
  let E := observed hab hH S σ
  change (∑ i, max (Rank.low _ _ i - v) 0) ≤ E (blockExcess b R v)
  let f (i : Λ) (τ : Config Λ N) := (block R (fun y => tip b y τ) i)^2
  have hf (i : Λ) : Continuous (f i) := (continuous_average (continuous_tip b) R i).pow 2
  have hg (i : Λ) : Continuous (fun τ => max (f i τ - v) 0) :=
    ((hf i).sub continuous_const).max continuous_const
  unfold blockExcess
  rw [E.sum _ hg]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [low_eq hab hH]
  refine max_le ?_ (E.const_le (hg i) (fun _ => le_max_right _ _))
  have ha := E.mono ((hf i).sub (continuous_const (y := v))) (hg i)
    (fun _ => le_max_left _ _)
  erw [E.sub (hf i) continuous_const, E.const] at ha
  exact ha

theorem mean_blockExcess (hab : a ≠ b) (hC : 0 < C)
    (hν : Record.Regular (lattice β a b k s h) (readings hab) C (Record.ripple N k h))
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hR : 0 < R) (hR' : R ≤ 2^(k+2)) {L : ℝ} (hL : 0 ≤ L) :
    mean (dyadicAction β a b k s h) (blockExcess b R (L/R)) ≤
      (4*(2*Real.exp 4*(h+s))^2 + 4*response N^2*Record.ripple N k h +
        4*Real.exp (-(L/(32*lowVariance N C)))) * V := by
  let E := ordinary (continuous_dyadicAction β a b k s h)
  have hc (i : Λ) : Continuous (fun τ =>
      max ((block R (fun y => tip b y τ) i)^2 - L/R) 0) :=
    (((continuous_average (continuous_tip b) R i).pow 2).sub continuous_const).max continuous_const
  change E (blockExcess b R (L/R)) ≤ _
  unfold blockExcess
  rw [E.sum _ hc]
  refine (Finset.sum_le_sum (fun i _ => block_tail hab hC hν hs hs' hh hh' hR hR' i hL)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
