module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Size
import Mathlib.Tactic.Linarith

/-! The fourth arm masses of the outer windows of reconnect/backward.md have a
positive lower bound at every radius with an admissible window. One site of the
window carries a fixed part of its normalization, and its table is bounded below
by a power of the ordinary two-point function. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter MeasureTheory
open Duration (Window two unit arm windowed windowed_unit windowed_smul replace_le unit_nonneg)
open Growth (table_replicate)
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a b C : ℝ} {R m : ℕ} {w : Window}

theorem windowed_replicate (ht : IsTranslationInvariant ν) (k : ℕ) (x : Site) :
    windowed i j ν (.replicate k (unit 0)) (.replicate k (unit x)) = charge i j k ν x := by
  have h := windowed_unit i j ν (.replicate k 0) (.replicate k x)
  rwa [Multiset.map_replicate, Multiset.map_replicate, table_replicate ht, sub_zero] at h

/-- A window above a multiple of another one, in all negative places. -/
theorem windowed_mono (h : BoundaryState β ν) (hij : i ≠ j) {P : Multiset Window}
    (hP : ∀ v ∈ P, 0 ≤ v) {u : Window} (hu : 0 ≤ u) (hw : 0 ≤ w) {r : ℝ} (hr : 0 ≤ r)
    (hl : r • u ≤ w) (k : ℕ) :
    r ^ k * windowed i j ν P (.replicate k u) ≤ windowed i j ν P (.replicate k w) := by
  have h₁ := replace_le (Duration.positive h hij) hP hw (.replicate k (r • u)) (fun v hv => by
    rw [Multiset.eq_of_mem_replicate hv]
    exact ⟨smul_nonneg hr hu, hl⟩) 0 (by simp)
  have h₂ := windowed_smul (i := i) (j := j) (ν := ν) P 0 r (.replicate k u)
  simp only [Multiset.map_replicate, Multiset.card_replicate, add_zero] at h₁ h₂
  rwa [h₂] at h₁

theorem arm_nonneg (h : BoundaryState β ν) (hij : i ≠ j) (hw : 0 ≤ w) (k : ℕ) :
    0 ≤ arm i j ν w k := by
  rw [arm, Duration.row, Multiset.replicate_zero, zero_add]
  refine div_nonneg (Duration.positive h hij _ _ ?_ ?_) (Nat.cast_nonneg _) <;> intro v hv <;>
    rw [Multiset.eq_of_mem_replicate hv]
  exacts [unit_nonneg 0, hw]

/-- One site of a window bounds the arm mass from below. -/
theorem single_le_arm (h : BoundaryState β ν) (hij : i ≠ j) (hw : 0 ≤ w) (k : ℕ) (x : Site) :
    w x ^ k * charge i j k ν x / k.factorial ≤ arm i j ν w k := by
  rw [arm, Duration.row, Multiset.replicate_zero, zero_add, Nat.sub_zero, ← windowed_replicate h.stationary]
  refine div_le_div_of_nonneg_right (windowed_mono h hij (fun v hv => ?_) (unit_nonneg x) hw (hw x)
    (fun y => ?_) k) (Nat.cast_nonneg _)
  · rw [Multiset.eq_of_mem_replicate hv]
    exact unit_nonneg 0
  · rw [Finsupp.smul_apply, unit, Finsupp.single_apply]
    split_ifs with hx
    · rw [smul_eq_mul, mul_one, hx]
    · rw [smul_zero]
      exact hw y

theorem shell_support (hR : 0 < R) (hb : b ≤ m) (hw : IsShell i j ν a b C R w) :
    w.support ⊆ box (m * R) := by
  intro x hx
  have h₁ := (hw.support x (Finsupp.mem_support_iff.mp hx)).2.trans hb
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (abs_le.mp ?_)
  have h₂ := (PiLp.norm_apply_le (Tensor.point R x) k).trans h₁
  rw [Tensor.point, Real.norm_eq_abs, abs_div, abs_of_pos hR', div_le_iff₀ hR'] at h₂
  exact_mod_cast h₂

theorem two_origin (ht : IsTranslationInvariant ν) {S : Finset Site} (hS : w.support ⊆ S) :
    two i j ν (unit 0) w = ∑ x ∈ S, w x * charge i j 1 ν x := by
  rw [Ratio.two_sum ht, unit, Finsupp.support_single 0 one_ne_zero, Finset.sum_singleton]
  simp only [Finsupp.single_eq_same, one_mul, sub_zero]
  refine Finset.sum_subset hS fun x _ hx => ?_
  rw [Finsupp.notMem_support_iff.mp hx, zero_mul]

/-- A lower bound for all shells at one radius. -/
theorem exists_arm_lower (h : BoundaryState β ν) (hij : i ≠ j) (hR : 0 < R) (hb : b ≤ m) :
    ∃ e > 0, ∀ w, IsShell i j ν a b C R w → e ≤ arm i j ν w 4 := by
  set S := box (m * R)
  set H := C / ((R : ℝ) ^ 3 * axial i j ν R)
  have hS : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, by
    simp only [S, box, Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun _ => ⟨neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩⟩)
  by_cases hH : 0 < H
  swap
  · refine ⟨1, one_pos, fun w hw => absurd hw.unit ?_⟩
    have : w = 0 := Finsupp.ext fun x =>
      le_antisymm ((hw.height x).trans (not_lt.mp hH)) (hw.nonneg x)
    rw [this, Ratio.two_sum h.stationary]
    simp
  refine ⟨(S.card : ℝ)⁻¹ ^ 4 * ((S.card : ℝ)⁻¹ / H) ^ 16 / 24, by positivity, fun w hw => ?_⟩
  have h₁ : ∑ x ∈ S, w x * charge i j 1 ν x = 1 :=
    (two_origin h.stationary (shell_support hR hb hw)).symm.trans hw.unit
  obtain ⟨x, -, hx⟩ : ∃ x ∈ S, (S.card : ℝ)⁻¹ ≤ w x * charge i j 1 ν x := by
    by_contra! hn
    have h₂ := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.cast_pos.mp hS)) hn
    rw [h₁, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS.ne'] at h₂
    exact lt_irrefl _ h₂
  have hV := Growth.charge_nonneg h hij 1 x
  have hV₁ := (abs_le.mp (Growth.abs_charge_le_one hij h.stationary 1 x)).2
  have h₂ : (S.card : ℝ)⁻¹ ≤ w x := hx.trans (mul_le_of_le_one_right (hw.nonneg x) hV₁)
  have h₃ : (S.card : ℝ)⁻¹ / H ≤ charge i j 1 ν x := by
    rw [div_le_iff₀' hH]
    exact hx.trans (mul_le_mul_of_nonneg_right (hw.height x) hV)
  refine le_trans ?_ (single_le_arm h hij hw.nonneg 4 x)
  rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]]
  have h₄ := Frame.charge_power_le h hij (k := 4) (by norm_num) x
  norm_num at h₄
  gcongr
  exact (pow_le_pow_left₀ (by positivity) h₃ 16).trans h₄

theorem floor_le (h : BoundaryState β ν) (hij : i ≠ j) {n : ℕ} (hw : IsShell i j ν a b C (2 ^ n) w) :
    floor i j ν a b C n ≤ arm i j ν w 4 := by
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hw)
  rintro _ ⟨v, hv, rfl⟩
  exact arm_nonneg h hij hv.nonneg 4

theorem floor_pos (h : BoundaryState β ν) (hij : i ≠ j) {n : ℕ}
    (hw : ∃ w, IsShell i j ν a b C (2 ^ n) w) : 0 < floor i j ν a b C n := by
  obtain ⟨m, hm⟩ := exists_nat_ge b
  obtain ⟨e, he, hl⟩ := exists_arm_lower (a := a) (C := C) h hij (R := 2 ^ n) (by positivity) hm
  refine he.trans_le (le_csInf (Set.Nonempty.image _ hw) ?_)
  rintro _ ⟨v, hv, rfl⟩
  exact hl v hv

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
