module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Moment.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Rows.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Four-thirds moments in a heated row below the mass cutoff.
Both the threshold and the square price are chosen before the
temperature, mesh and time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical NonGaussian Threshold MeasureTheory Finset
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.Displacement.Report.White (translated_square)
open Thermal Thermal.Length.Return Thermal.Reheat
open scoped Classical

variable {ν : Thermal.Bond.State} {β a s b J K C η c : ℝ}

private theorem warm_translate (hν : Active ν) (V : Finset Site)
    (R : ℕ) (x : Site) :
    (∑ y ∈ V, twoPoint ν (x-y)^2) ≤ (∑ y ∈ box R, twoPoint ν y^2) +
      V.card * axial ν R ^ 2 := by
  rw [← sum_filter_add_sum_filter_not V (fun y => y-x ∈ box R)]
  refine add_le_add ?_ ?_
  · simp_rw [show ∀ y, twoPoint ν (x-y) = twoPoint ν (y-x) from fun y => by
      rw [← hν.twoPoint_neg (x-y),neg_sub]]
    exact translated_square ν fun _ hy => (mem_filter.mp hy).2
  refine (sum_le_sum (g := fun _ => axial ν R^2) fun y hy => ?_).trans ?_
  · rw [← hν.twoPoint_neg (x-y),neg_sub]
    exact pow_le_pow_left₀ (hν.twoPoint_nonneg _) (hν.magnetic_order.le_axis (le_of_not_ge (fun hz =>
      (mem_filter.mp hy).2 (mem_box_norm.mpr hz)))) 2
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (sq_nonneg _)

theorem moment_heated (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) :
    ∃ (n : ℕ) (K : ℝ), 1 ≤ n ∧ 0 < K ∧
      ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ a s J b B : ℝ, 0 < a → 0 < s → 0 < J →
        a ≤ s → a ≤ J*s → n ≤ ⌈s/a⌉₊ → (⌈s/a⌉₊:ℝ) * m β ≤ 1 →
        b*b*axial (XY.freeState β) ⌈s/a⌉₊ ≤ B → ∀ x : Site,
        (∑ y ∈ box ⌈J*s/a⌉₊, (a/s)^3 * (1+b*b*twoPoint (XY.freeState β) (x-y))^(4/3:ℝ))
          ≤ J*(216+432*J^3+16*((K+216*J^3)*B^2)) := by
  obtain ⟨n,d,hn,hd,hb⟩ := hg.density hη hc
  obtain ⟨D,hD,hsq⟩ := Infrared.White.bubble_le hη (inv_pos.mpr hc)
  refine ⟨n,D/d^2,hn,by positivity,fun β hβ a s J b B ha hs hJ h₁ h₂ h₃ h₄ h₅ => ?_⟩
  let R := ⌈s/a⌉₊
  let μ := XY.freeState β
  have hu := Active.of_mem (Length.in_band hβ)
  have hr : 1 ≤ R := hn.trans h₃
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hl := hb β hβ R h₃ h₄
  have hq := hsq hu R hr (hg.history hc hβ h₄)
  have hm : boxSum μ R ≤ axial μ R * (R:ℝ)^3 / d := by
    rw [boxDensity,← mul_div_assoc,div_le_iff₀ (by positivity)] at hl
    rw [le_div_iff₀ hd,mul_comm]
    exact hl
  have ht : 0 ≤ boxSum μ R := sum_nonneg fun _ _ => hu.twoPoint_nonneg _
  have hz : (∑ z ∈ box R, twoPoint μ z^2) ≤ D/d^2*(R:ℝ)^3 * axial μ R ^ 2 := by
    refine hq.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ ht hm 2) (by positivity)) hD.le).trans_eq ?_)
    field_simp
  intro x
  let V := box ⌈J*s/a⌉₊
  have hv : (V.card : ℝ) ≤ 216*J^3*(R:ℝ)^3 := by
    have h₁ := Thermal.Dose.volume (Nat.ceil_pos.mpr (div_pos (mul_pos hJ hs) ha))
    have h₂ : (⌈J*s/a⌉₊ : ℝ) ≤ 2*J*R := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ J*s/a)).le.trans ?_
      have h₃ := (one_le_div ha).mpr h₂
      have h₄ := mul_le_mul_of_nonneg_left (Nat.le_ceil (s/a)) hJ.le
      rw [← mul_div_assoc] at h₄
      linarith
    exact h₁.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 3)
      (by norm_num : (0:ℝ) ≤ 27)).trans_eq (by ring))
  refine moment_bound hu.twoPoint_nonneg ha hs hJ h₁ h₂ ?_ x
  intro z
  rw [show (fun y => (b*b*twoPoint μ (z-y))^2) = fun y =>
    (b*b)^2 * twoPoint μ (z-y)^2 by funext y; rw [mul_pow],← mul_sum]
  have ht := (warm_translate hu V R z).trans (add_le_add hz
    (mul_le_mul_of_nonneg_right hv (sq_nonneg _)))
  have hm := pow_le_pow_left₀ (mul_nonneg (mul_self_nonneg b) (hu.axial_nonneg R)) h₅ 2
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (D/d^2)+216*J^3))
    (by positivity : 0 ≤ (R:ℝ)^3))
  exact le_of_eq (by unfold R; ring)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
