module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Gradient.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Gradient.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Gradient

/-! The first single-mirror difference bound holds on the actual
thermal free state in each of the three lattice directions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open Displacement (InBox coord_le step step_mem stepCost stepCost_one stepCost_pos
  cost_div mirror_pair rate rate_pos cost rate_le_cost)
open QFTInfra.LatticeMaximalCorrelation (incr)
open Shell (mirror mirror_nonneg)
open Shell.Slide (ratioCost ratioCost_pos)

variable (b : Length.Band) {X : Observable} {r s : ℕ}

theorem transverse (hX : InBox (XY.freeState b) r X)
    {i : Fin 3} (hi : 2 ≠ i) {h d : ℕ} (hr : r ≤ h) (hd : 0 < d)
    (hp : ratioCost * d ≤ s-h) :
    mirror (XY.freeState b) (incr (step i) X) s ≤
      (1 / (16*d)) * mirror (XY.freeState b) X h := by
  have hs : h < s := by
    have := (Nat.mul_pos ratioCost_pos hd).trans_le hp
    omega
  refine le_of_tendsto_of_tendsto (tendsto_difference b hX s (step i))
    ((tendsto_mirror_cut b hX h).const_mul _) ?_
  filter_upwards with j
  let Y := orbitCut X j
  have hl : Shell.Slide.Local (Shell.Slide.lower 2 h) Y := by
    refine ⟨orbitCut_bounded hX.measurable j, (box r : Set Site), (box r).finite_toSet,
      ?_,orbitCut_dependsOn hX.dependsOn j⟩
    intro x hx
    exact (coord_le hx 2).2.trans (Int.ofNat_le.mpr hr)
  have hg := Shell.Slide.gradient_lower (Length.input b).reflected hi hl
    (Nat.zero_lt_one) hd hp
  rw [Nat.cast_one,Nat.cast_one,show (h:ℤ)+↑(s-h) = (s:ℤ) by omega] at hg
  have hb := Real.sqrt_le_sqrt hg
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at hb
  change mirror (XY.freeState b) (incr _ Y) s ≤ (1 / (16*d)) * mirror (XY.freeState b) Y h
  rw [mirror_pair,mirror_pair]
  exact hb

theorem gradient (hX : InBox (XY.freeState b) r X) {h : ℕ}
    (hr : r ≤ h) (hs : h < s) (i : Fin 3) :
    mirror (XY.freeState b) (incr (step i) X) s ≤ stepCost / ((s-h : ℕ) : ℝ) *
      mirror (XY.freeState b) X h := by
  by_cases hi : 2 = i
  · subst i
    exact (normal b hX hr hs).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right stepCost_one (Nat.cast_nonneg _)) (mirror_nonneg ..))
  let p := s-h
  have hp : 0 < p := Nat.sub_pos_of_lt hs
  by_cases hlarge : ratioCost ≤ p
  · let d := p / ratioCost
    have hd : 0 < d := Nat.div_pos hlarge ratioCost_pos
    have hd' : ratioCost*d ≤ p := Nat.mul_div_le p ratioCost
    have hup : p < ratioCost * (d+1) := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      have hm := Nat.add_lt_add_right (Nat.mod_lt p ratioCost_pos) (ratioCost*d)
      exact (Nat.mod_add_div p ratioCost).symm.trans_lt hm
    have hpd : p ≤ 2*ratioCost*d := by
      have := Nat.mul_le_mul_left ratioCost (show d+1 ≤ 2*d by omega)
      rw [← mul_assoc,mul_comm ratioCost 2] at this
      exact hup.le.trans this
    exact (transverse b hX hi hr hd hd').trans
      (mul_le_mul_of_nonneg_right (cost_div hp hd hpd) (mirror_nonneg ..))
  · have hu := step_mem i
    have h₁ := shift_le b hX hr (show h+1 ≤ s from hs) hu
    have h₂ := mirror_antitone b hX hr hs.le
    have h₃ : (2:ℝ) ≤ stepCost / (p:ℝ) := by
      rw [le_div_iff₀ (by positivity),stepCost]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge hlarge)) (by norm_num)
    refine (sub_le b ((move_inBox b hX hu).enlarge (by omega : r+1 ≤ s))
      (hX.enlarge (hr.trans hs.le))).trans ?_
    exact (add_le_add h₁ h₂).trans ((two_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right h₃ (mirror_nonneg ..)))

theorem gradient_with_margin (hX : InBox (XY.freeState b) r X)
    {h t : ℕ} (hr : r ≤ h) (ht : h < t) (hs : s ≤ 8*(t-h))
    (hp : 0 < s) (i : Fin 3) :
    mirror (XY.freeState b) (incr (step i) X) t ≤ rate / s * mirror (XY.freeState b) X h := by
  refine (gradient b hX hr ht i).trans (mul_le_mul_of_nonneg_right ?_ (mirror_nonneg ..))
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hp)]
  have ha : (s:ℝ) ≤ 8 * ((t-h : ℕ) : ℝ) := by exact_mod_cast hs
  exact (mul_le_mul_of_nonneg_left ha stepCost_pos.le).trans_eq (by unfold rate; ring)

theorem first_le (hX : InBox (XY.freeState b) r X) (hr : 0 < r) (hs : 8*r ≤ s) (i : Fin 3) :
    mirror (XY.freeState b) (incr (step i) X) s ≤ cost / s * mirror (XY.freeState b) X (s/2) := by
  refine (gradient_with_margin b hX (by omega : r ≤ s/2) (by omega : s/2 < s)
    (by omega : s ≤ 8 * (s-s/2)) (by omega) i).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right rate_le_cost (Nat.cast_nonneg _)) (mirror_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
