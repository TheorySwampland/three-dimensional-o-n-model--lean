module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Fluctuation
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Excess
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Shift
import Mathlib.Tactic

/-! Block fluctuations of transverse pendant coordinates, with the finite-volume
spatial mean and perturbation of the conditional drift charged separately. -/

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

theorem abs_block_le (hR : 0 < R) {u : Λ → ℝ} {d : ℝ} (hu : ∀ y, |u y| ≤ d) (x : Λ) :
    |block R u x| ≤ d := by
  rw [← Record.sum_share]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (f := fun y => |Record.share R x y * u y|) (g := fun y => Record.share R x y * d)
    fun y _ => ?_).trans_eq ?_)
  · rw [abs_mul, abs_of_nonneg (Record.share_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hu y) (Record.share_nonneg _ _)
  rw [← Finset.sum_mul, Record.sum_row hR, one_mul]

theorem continuous_average {U : Λ → Config Λ N → ℝ} (hU : ∀ x, Continuous (U x))
    (R : ℕ) (x : Λ) : Continuous (fun τ => block R (fun y => U y τ) x) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => hU _)

def spaceMean (b : Fin N) (τ : Config Λ N) := V⁻¹ * ∑ y, foot b y τ

theorem continuous_spaceMean (b : Fin N) : Continuous (spaceMean (k := k) b) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_foot _ _)

theorem mean_space_square (hab : a ≠ b) (hC : 0 < C)
    (hν : Record.Regular (lattice β a b k s h) (readings hab) C (Record.ripple N k h)) :
    mean (dyadicAction β a b k s h) (fun τ => spaceMean b τ ^ 2) ≤ Record.ripple N k h := by
  have hu := hν.spatial _ (Record.coordinate_mem hab b)
  rw [← hν.mean_site hC (Record.coordinate_mem hab b) 0,
    Record.integral_lattice (Record.continuous_site (continuous_coordinate b) 0)] at hu
  have hz : mean (dyadicAction β a b k s h)
      (fun σ => (Record.lower σ 0).val b) = 0 :=
    Compare.mean_pendant_zero (dyadicProjection k) b hab.symm (.inl 0)
  rw [hz] at hu
  simp only [sub_zero] at hu
  erw [Record.integral_lattice ((Record.continuous_spatial (k := k)
    (continuous_coordinate b)).pow 2)] at hu
  exact hu

def lowVariance (N : ℕ+) (C : ℝ) := 2 + 502*C*response N^2

theorem lowVariance_pos (N : ℕ+) (hC : 0 < C) : 0 < lowVariance N C := by
  unfold lowVariance
  positivity

theorem block_tail (hab : a ≠ b) (hC : 0 < C)
    (hν : Record.Regular (lattice β a b k s h) (readings hab) C (Record.ripple N k h))
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hR : 0 < R) (hR' : R ≤ 2^(k+2)) (x : Λ) {L : ℝ} (hL : 0 ≤ L) :
    mean (dyadicAction β a b k s h) (fun τ =>
      max ((block R (fun y => tip b y τ) x)^2 - L/R) 0) ≤
      4*(2*Real.exp 4*(h+s))^2 + 4*response N^2*Record.ripple N k h +
        4*Real.exp (-(L/(32*lowVariance N C))) := by
  let M := spaceMean (k := k) b
  let W (τ : Config Λ N) := block R (fun y => tip b y τ) x
  let X (τ : Config Λ N) := response N * (block R (fun y => foot b y τ) x - M τ)
  let Y (τ : Config Λ N) := block R (fun y => noise a b s h ∅ y τ) x
  have hW : Continuous W := continuous_average (continuous_tip b) R x
  have hM : Continuous M := continuous_spaceMean b
  have hX : Continuous X := ((continuous_average (continuous_foot b) R x).sub hM).const_mul _
  have hY : Continuous Y := continuous_average (continuous_noise a b s h ∅) R x
  let E := ordinary (continuous_dyadicAction β a b k s h)
  refine excess_le E hW hX hY hM (fun τ =>
    abs_block_le hR (fun y => abs_coordinate_le (τ (.inr y)) b) x) ?_
    (mean_space_square hab hC hν) (by positivity) (lowVariance_pos N hC) hL ?_ ?_
  · intro τ
    have hb (y : Λ) : |drift a b s h y τ - response N * foot b y τ| ≤
        2*Real.exp 4*(h+s) := by
      have he := Compare.abs_leaf_sub_le hab hs hs' hh hh' (continuous_coordinate b)
        (fun u => abs_coordinate_le u b) (τ (.inl y))
      rw [Compare.leaf_zero] at he
      exact he
    refine le_trans (le_of_eq (congrArg abs ?_)) (abs_block_le hR hb x)
    simp only [X, Y, block, noise, Finset.notMem_empty, ↓reduceIte,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · intro z
    have hz := block_exp hν hC (Record.coordinate_mem hab b) hR hR' x (z*response N)
    have ht := (Record.continuous_block (continuous_coordinate b) R x).sub
      (Record.continuous_spatial (continuous_coordinate b))
    erw [Record.integral_lattice (ht.const_mul (z*response N)).rexp] at hz
    unfold X
    simp only [← mul_assoc z]
    refine hz.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity)))
    unfold lowVariance
    nlinarith only [sq_nonneg z]
  intro z
  refine (noise_exp a b β s h hR hR' x z).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)))
  exact le_add_of_nonneg_right (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
