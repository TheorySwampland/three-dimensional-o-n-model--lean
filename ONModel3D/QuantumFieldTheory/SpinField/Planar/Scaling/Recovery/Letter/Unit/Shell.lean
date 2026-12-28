module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Shell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Relative continuity of the critical susceptibility at the
boundary of a cube. All points of the thin shell are controlled
by the correlation on the inner axial face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit

open MeasureTheory Filter NonGaussian Threshold Critical
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

def inside (t : ℝ) (n : ℕ) := ⌊(1-2*t)*n⌋₊

def outside (t : ℝ) (n : ℕ) := ⌊(1+t)*n⌋₊

def loss (t : ℝ) := (2+3*t)^3 - (2-5*t)^3

def price (t : ℝ) := 1 + loss t * (2^3 * pointDecayConstant)

theorem price_limit : Tendsto price (𝓝 0) (𝓝 1) := by
  have h : Continuous price := by unfold price loss; fun_prop
  simpa only [show price 0 = 1 by norm_num [price,loss]] using h.tendsto 0

variable {ν : ProbabilityMeasure Ω} {t : ℝ} {n : ℕ}

theorem order (ht : 0 < t) (hn : 0 < n) : inside t n ≤ n ∧ n ≤ outside t n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact ⟨Nat.floor_le_of_le (by nlinarith only [ht,hp]),Nat.le_floor (by nlinarith only [ht,hp])⟩

private theorem loss_nonneg (ht : 0 < t) (hu : t < 1/6) : 0 ≤ loss t :=
  sub_nonneg.mpr (pow_le_pow_left₀ (by linarith only [hu]) (by linarith only [ht]) _)

theorem one_le_price (ht : 0 < t) (hu : t < 1/6) : 1 ≤ price t :=
  le_add_of_nonneg_right (mul_nonneg (loss_nonneg ht hu)
    (mul_nonneg (by norm_num) pointDecayConstant_pos.le))

private theorem card_le (ht : 0 < t) (hu : t < 1/6) (hn : 0 < n) (hb : 1 ≤ t*n) :
    ((box (outside t n) \ box (inside t n)).card : ℝ) ≤ loss t * (n:ℝ)^3 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hi,ho⟩ := order ht hn
  have hh : 0 ≤ (2-5*t)*(n:ℝ) := mul_nonneg (by linarith only [hu]) hp.le
  have hl : (2-5*t)*(n:ℝ) ≤ 2*(inside t n:ℝ)+1 := by
    unfold inside
    linarith only [Nat.lt_floor_add_one ((1-2*t)*n),hb]
  have hr : 2*(outside t n:ℝ)+1 ≤ (2+3*t)*(n:ℝ) := by
    unfold outside
    linarith only [Nat.floor_le (show 0 ≤ (1+t)*n by positivity),hb]
  have hs := Cut.box_subset (hi.trans ho)
  rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs),box_card,box_card]
  push_cast
  rw [loss,sub_mul,← mul_pow,← mul_pow]
  exact sub_le_sub (pow_le_pow_left₀ (by positivity) hr _) (pow_le_pow_left₀ hh hl _)

theorem shell (hν : IsFreeBoundaryState betaChi ν)
    (ht : 0 < t) (hu : t < 1/6) (hn : 0 < n) (hb : 1 ≤ t*n) :
    boxSum ν (outside t n) ≤ price t * boxSum ν (inside t n) := by
  let r := inside t n
  let R := outside t n
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh : n ≤ 2*r := by
    suffices h : (n:ℝ) ≤ 2*(r:ℝ) by exact_mod_cast h
    unfold r inside
    linarith only [Nat.lt_floor_add_one ((1-2*t)*n),hb,mul_lt_mul_of_pos_right hu hp]
  have hr : 0 < r := by omega
  have hR : r ≤ R := (order ht hn).1.trans (order ht hn).2
  have hc := card_le ht hu hn hb
  have ha := axial_upper hν hr
  have ha' : (n:ℝ)^3 * axial ν r ≤ 2^3 * pointDecayConstant * boxSum ν r := by
    have hg : (n:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast hh
    refine (mul_le_mul (pow_le_pow_left₀ hp.le hg 3) ha
      (axial_nonneg hν _) (by positivity)).trans_eq ?_
    field_simp
  have hs := Finset.sum_sdiff (f := twoPoint ν) (Cut.box_subset hR)
  change ∑ x ∈ box R \ box r, twoPoint ν x + boxSum ν r = boxSum ν R at hs
  change boxSum ν R ≤ price t * boxSum ν r
  rw [← hs,price,add_mul,one_mul,add_comm _ (boxSum ν r)]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_card_nsmul _ _ (axial ν r) (fun x hx =>
    twoPoint_le_axial_of_notMem hν (Finset.mem_sdiff.mp hx).2)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (axial_nonneg hν _)).trans ?_
  rw [mul_assoc,mul_assoc (loss t)]
  exact mul_le_mul_of_nonneg_left ha' (loss_nonneg ht hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit
end
