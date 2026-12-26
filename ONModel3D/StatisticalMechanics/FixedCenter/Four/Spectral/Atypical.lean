module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Moment
import Mathlib.Tactic

/-! An unselected pendant can have an atypical magnetic reading only when
the prediction of its lattice coordinate has a comparable deviation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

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

open Variance (chance chance_mono chance_add chance_const_mul tame_test tame_const)
open Upper (tail atypical)
variable {B r M q : ℝ}

def separation (N : ℕ+) := 4 * (1 + |response N|)

theorem separation_ge (N : ℕ+) : 1 ≤ separation N := by
  unfold separation
  linarith only [abs_nonneg (response N)]

theorem atypical_le {x y : ℝ} (hm : 0 < M)
    (hx : |x-M| ≤ |q| * |y| + M/4) :
    atypical M x ≤ 52*q^2 * outside (M / (4*(1+|q|))) y := by
  unfold atypical outside
  by_cases he : M/2 ≤ x ∧ x ≤ 2*M
  · rw [ite_eq_left he]
    split <;> positivity
  rw [ite_eq_right he]
  have hd : M/2 ≤ |x-M| := by
    by_contra! h
    have hh := abs_lt.mp h
    exact he ⟨by linarith,by linarith⟩
  have hy : M / (4*(1+|q|)) ≤ |y| := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hx, hd, abs_nonneg y]
  rw [ite_eq_left hy]
  have hu : |x-M| ≤ 2*|q| * |y| := by linarith only [hx,hd]
  have hx' : |x| ≤ 3*|x-M| := by
    have hh := abs_sub_le x M (0:ℝ)
    rw [sub_zero, sub_zero, abs_of_pos hm] at hh
    linarith only [hh,hd]
  have ha := pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have hb := pow_le_pow_left₀ hm.le (by linarith only [hd] : M ≤ 2*|x-M|) 2
  have hc := pow_le_pow_left₀ (abs_nonneg _) hu 2
  simp only [mul_pow,sq_abs] at ha hb hc
  linarith only [ha,hb,hc]

variable [DecidableEq T] {H : Config T N → ℝ} {Q : (T → Bool) → History T N}

def magnetic (hab : a ≠ b) (H : Config T N → ℝ) (Q : (T → Bool) → History T N)
    (ω : T → Bool) (σ : Config T N) (i : T) := look hab H (tip a i) (Q ω σ) σ

def discrepancy (hab : a ≠ b) (H : Config T N → ℝ) (Q : (T → Bool) → History T N)
    (i : T) (ω : T → Bool) (σ : Config T N) :=
  look hab H (foot a i) (Q ω σ) σ - mean H (foot a i)

theorem magnetic_abs (hab : a ≠ b) (hH : Continuous H) (Q : (T → Bool) → History T N)
    (ω σ i) : |magnetic hab H Q ω σ i| ≤ 1 :=
  Record.abs_look_le hab hH (continuous_tip a i) (fun _ => abs_coordinate_le _ _) σ

theorem discrepancy_abs (hab : a ≠ b) (hH : Continuous H) (Q : (T → Bool) → History T N)
    (i ω σ) : |discrepancy hab H Q i ω σ| ≤ 2 := by
  have hc := continuous_foot (T := T) a i
  exact (abs_sub _ _).trans ((add_le_add
    (Record.abs_look_le hab hH hc (fun _ => abs_coordinate_le _ _) σ)
    ((ordinary hH).abs_le hc (fun _ => abs_coordinate_le _ _))).trans_eq (by norm_num))

theorem tame_discrepancy (hab : a ≠ b) (hH : Continuous H) (hQ : Reads a b Q) (i ω) :
    Tame (discrepancy hab H Q i ω) :=
  Precise.tame_sub (Variance.tame_look hab hH (continuous_foot a i) (hQ ω).2.1) (tame_const _)

theorem tame_tail (hab : a ≠ b) (hH : Continuous H) (hQ : Reads a b Q) (M : ℝ) (ω) :
    Tame (fun σ => tail M (magnetic hab H Q ω σ)) := by
  refine Precise.tame_sum _ (f := fun i σ => atypical M (magnetic hab H Q ω σ i)) fun i => ?_
  have hm : Measurable (fun σ => magnetic hab H Q ω σ i) :=
    (Variance.tame_look hab hH (continuous_tip a i) (hQ ω).2.1).1
  refine ⟨Measurable.ite ((measurableSet_le measurable_const hm).inter
    (measurableSet_le hm measurable_const)) measurable_const
    ((hm.pow_const 2).add_const _), 1+M^2, fun σ => ?_⟩
  dsimp only [atypical]
  split
  · simp only [abs_zero]; positivity
  rw [abs_of_nonneg (by positivity)]
  exact add_le_add ((sq_le_one_iff_abs_le_one _).mpr (magnetic_abs hab hH Q ω σ i)) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
