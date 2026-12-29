module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Row.Kernel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform ordinary response on a horizontal plate at the critical law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open Finset MeasureTheory NonGaussian NonGaussian.Threshold
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table
open Critical (mem_box_norm pointDecayConstant pointDecayConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Every row of the ordinary response on a plate is at most a constant
times the number of plate sites and the three-dimensional box density. -/
theorem row (hν : IsFreeBoundaryState betaChi ν) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ t : ℕ, 1 ≤ t → ∀ z : Site, ∀ x ∈ plate t z,
      (∑ y ∈ plate t z, twoPoint ν (x-y)) ≤ H * (plate t z).card * boxDensity ν t := by
  obtain ⟨C,hC,hpoint⟩ := point_kernel hν
  let H := max 1 (3600*C*pointDecayConstant)
  have hH : 1 ≤ H := le_max_left _ _
  refine ⟨H,hH,?_⟩
  intro t ht z x hx
  let R := 6*t
  have hR : 1 ≤ R := by unfold R; omega
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  let I := Position.rowSet 0 R
  let W (n : ℤ) := Position.weight (3/4) R n
  let K := C * axial ν R
  have hK : 0 ≤ K := mul_nonneg hC.le (axial_pos hν _).le
  let offset (y : Site) : ℤ × ℤ := ((x-y) 1,(x-y) 2)
  have hcoord (y : Site) (hy : y ∈ plate t z) (i : Fin 3) : |((x-y) i:ℝ)| ≤ R := by
    have hx' := mem_box_norm.mp (mem_plate.mp hx).1
    have hy' := mem_box_norm.mp (mem_plate.mp hy).1
    have hd : ‖x-y‖ ≤ (R:ℝ) := calc
      ‖x-y‖ = ‖(x-z)-(y-z)‖ := congrArg norm (by abel)
      _ ≤ ‖x-z‖+‖y-z‖ := norm_sub_le _ _
      _ ≤ ((3*t:ℕ):ℝ)+((3*t:ℕ):ℝ) := add_le_add hx' hy'
      _ = (R:ℝ) := by unfold R; push_cast; ring
    exact (Int.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ _).trans hd)
  have hinj : Set.InjOn offset (plate t z) := by
    intro y hy w hw he
    have h₀ := (mem_plate.mp hy).2.trans (mem_plate.mp hw).2.symm
    have h₁ : (x-y) 1 = (x-w) 1 := congrArg Prod.fst he
    have h₂ : (x-y) 2 = (x-w) 2 := congrArg Prod.snd he
    funext i
    fin_cases i
    · exact h₀
    · exact sub_right_inj.mp h₁
    · exact sub_right_inj.mp h₂
  have hrow : (∑ y ∈ plate t z, twoPoint ν (x-y)) ≤
      ∑ p ∈ I ×ˢ I, K*(W p.1*W p.2) := by
    refine sum_le_sum_of_injOn offset hinj (image_subset_iff.mpr ?_) ?_ ?_
    · intro y hy
      exact mem_product.mpr ⟨Position.mem_rowSet.mpr (by simpa only [add_zero] using hcoord y hy 1),
        Position.mem_rowSet.mpr (by simpa only [add_zero] using hcoord y hy 2)⟩
    · intro y hy
      exact hpoint R hR (x-y) 1 2 (hcoord y hy 1) (hcoord y hy 2)
    · intro p _ _
      exact mul_nonneg hK (mul_nonneg (Position.weight_nonneg hR') (Position.weight_nonneg hR'))
  have hprod : (∑ p ∈ I ×ˢ I, W p.1*W p.2) = (∑ n ∈ I, W n)^2 := by
    rw [sum_product,pow_two,sum_mul]
    simp_rw [mul_sum]
  have hsum : (∑ n ∈ I, W n) ≤ 10*(R:ℝ) := by
    have h := Position.sum_weight_le (α := (3/4:ℝ)) (by norm_num) (by norm_num) hR' (0:ℝ)
    simpa only [I,W,add_zero,show (2*(1+1/(1-(3/4:ℝ))):ℝ) = 10 by norm_num] using h
  have hsum_nonneg : 0 ≤ ∑ n ∈ I, W n :=
    sum_nonneg fun _ _ => Position.weight_nonneg hR'
  have ha : axial ν R ≤ pointDecayConstant * boxDensity ν t :=
    (axial_antitone hν (show t ≤ R by unfold R; omega)).trans
      (by simpa only [boxDensity,mul_div_assoc] using axial_upper hν ht)
  calc
    (∑ y ∈ plate t z, twoPoint ν (x-y)) ≤ ∑ p ∈ I ×ˢ I, K*(W p.1*W p.2) := hrow
    _ = K*(∑ n ∈ I, W n)^2 := by rw [← mul_sum,hprod]
    _ ≤ K*(10*(R:ℝ))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nonneg hsum 2) hK
    _ ≤ C*(pointDecayConstant * boxDensity ν t)*(10*(R:ℝ))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hC.le) (sq_nonneg _)
    _ = (3600*C*pointDecayConstant)*(t:ℝ)^2*boxDensity ν t := by unfold R; push_cast; ring
    _ ≤ H * (plate t z).card * boxDensity ν t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (plate_size ht z).1 (sq_nonneg _) (zero_le_one.trans hH))
        (boxDensity_pos hν ht).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
