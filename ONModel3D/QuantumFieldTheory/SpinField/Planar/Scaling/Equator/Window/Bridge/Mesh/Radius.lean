module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose a second dyadic partition for the forbidden strip.
It only serves to estimate the time and is independent of the
true-cell sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open StatisticalMechanics
open Ramp (Gap)
open Ramp.Budget.Geometry (core cell)

variable {c : Site} {R i j w : ℕ} {S J D : Finset Site} {N β η σ : ℝ}

theorem cell_count (g : Gap c R D) (hs : S ⊆ core g J w) (hi : 2^i ≤ R) :
    ((S.image (cell (2^i))).card:ℝ) ≤ 343 * ((R:ℝ)/2^i)^3 := by
  have hb := Ramp.Budget.Geometry.block_count (by positivity : 0 < (2:ℕ)^i) zero_lt_one
    (by rwa [mul_one] : 2^i*1 ≤ R) (hs.trans (Ramp.Budget.Geometry.core_cover g J w))
  simpa only [Ramp.Budget.Geometry.blocks,mul_one,Nat.cast_one,div_one,
    Nat.cast_pow,Nat.cast_two] using hb

theorem partition (g : Gap c R D) (hn : 1 ≤ N) (hb : 343 ≤ N^β)
    (hh : 2*β ≤ 1) (hr : (R:ℝ)/2^i = N) (hw : 1/g.width ≤ N^β) :
    ∃ j : ℕ, i ≤ j ∧ 16 * (2:ℝ)^j ≤ g.width * R ∧ (R:ℝ)/2^j ≤ N^(2*β) := by
  have hp := zero_lt_one.trans_le hn
  have he : 32 * N^β ≤ N^(2*β) := by
    rw [two_mul,Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right (by linarith only [hb]) (by positivity)
  have hN : N^(2*β) ≤ N := Real.rpow_le_self_of_one_le hn hh
  have hR : N ≤ R := hr.symm.le.trans (div_le_self (Nat.cast_nonneg _)
    (one_le_pow₀ one_le_two))
  obtain ⟨j,hj,hj'⟩ := Ramp.choose_ratio (r := R)
    (by positivity : 0 < 16*N^β) (by linarith only [he,hN,hR,hp])
  have hu : (R:ℝ)/2^j < N^(2*β) := hj'.trans_le (by linarith only [he])
  have hi := Ramp.ratio_order (m := i) (n := j) (r := R)
    (hu.trans_le (hN.trans hr.symm.le))
  refine ⟨j,hi.le,?_,hu.le⟩
  have hs := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).mp hj
  have ha := (div_le_iff₀ g.width_pos).mp hw
  calc
    _ ≤ 16 * (2:ℝ)^j * (N^β * g.width) := le_mul_of_one_le_right (by positivity) ha
    _ = g.width * (16*N^β*2^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs g.width_pos.le

theorem coarser (g : Gap c R D) (hs : S ⊆ core g J w)
    (hn : 1 ≤ N) (hb : 343 ≤ N^β) (hh : 100*β ≤ η) (hσ : 100*η ≤ σ)
    (hj : 2^j ≤ R) (ht : (R:ℝ)/2^j ≤ N^(2*β))
    (he : (S.card:ℝ) ≤ (R:ℝ)^3 * N^(-σ)) (hη : 0 < η) :
    ((S.image (cell (2^j))).card:ℝ) ≤ N^(η/4) ∧
      ((S.card:ℝ)/((2:ℝ)^j)^3)^(1/24:ℝ) ≤ N^(-(2*η)) := by
  have hp := zero_lt_one.trans_le hn
  have hu : ((R:ℝ)/2^j)^3 ≤ N^(6*β) := by
    refine (pow_le_pow_left₀ (by positivity) ht 3).trans_eq ?_
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1
    push_cast
    ring
  constructor
  · refine (cell_count g hs hj).trans ((mul_le_mul hb hu (by positivity) (by positivity)).trans ?_)
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hh,hη])
  have hd : (S.card:ℝ)/((2:ℝ)^j)^3 ≤ N^(6*β-σ) := by
    refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
    rw [mul_div_right_comm,← div_pow,sub_eq_add_neg,Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  refine (Real.rpow_le_rpow (by positivity) hd (by norm_num : (0:ℝ) ≤ 1/24)).trans ?_
  rw [← Real.rpow_mul hp.le]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hh,hη,hσ])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
