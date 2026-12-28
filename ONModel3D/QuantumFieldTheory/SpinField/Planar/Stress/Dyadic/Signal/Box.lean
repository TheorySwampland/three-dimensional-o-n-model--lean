module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variance of a normalized window in a translated box

The difference of two support sites lies in a box of twice the radius.
Normalizing by that susceptibility controls each row directly, without
a comparison between susceptibilities at different radii.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Signal

open Critical NonGaussian MeasureTheory
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : Finset Site} {w : Site → ℝ}
  {x₀ : Site} {ℓ K A : ℝ} {n : ℕ}

theorem normalizer_pos (hν : IsFreeBoundaryState betaChi ν) (hℓ : 1 ≤ ℓ) :
    0 < Real.sqrt (ℓ ^ 3 * boxSum ν (2 * ⌊ℓ⌋₊)) :=
  Real.sqrt_pos.mpr (mul_pos (pow_pos (zero_lt_one.trans_le hℓ) _) (Threshold.boxSum_pos hν _))

theorem variance_le_card (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ x ∈ s, ∀ y ∈ s, y - x ∈ box n) (hA : 0 ≤ A)
    (hw : ∀ x ∈ s, |w x| ≤ A) :
    variance ν s w ≤ (s.card : ℝ) * (A^2 * boxSum ν n) := by
  rw [variance, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  have hr : (∑ y ∈ s, twoPoint ν (y - x)) ≤ boxSum ν n :=
    sum_spinTwoPoint_le (Threshold.twoPoint_nonneg hν) (hs x hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
    ((mul_le_mul (hw x hx) (hw y hy) (abs_nonneg _) hA).trans_eq (sq A).symm)
    (Threshold.twoPoint_nonneg hν _)

theorem translated_card_le (hℓ : 1 ≤ ℓ) (hs : ∀ x ∈ s, x - x₀ ∈ box ⌊ℓ⌋₊) :
    (s.card : ℝ) ≤ 27 * ℓ ^ 3 := by
  have hc : s.card ≤ (box ⌊ℓ⌋₊).card :=
    Finset.card_le_card_of_injOn (fun x => x - x₀) (fun x hx => hs x hx)
      (fun _ _ _ _ e => sub_left_injective e)
  rw [box_card] at hc
  have he : (s.card : ℝ) ≤ (2 * (⌊ℓ⌋₊ : ℝ) + 1)^3 := by exact_mod_cast hc
  refine he.trans ((pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (⌊ℓ⌋₊ : ℝ) + 1)
    (show 2 * (⌊ℓ⌋₊ : ℝ) + 1 ≤ 3 * ℓ by
      linarith [Nat.floor_le (zero_lt_one.trans_le hℓ).le]) 3).trans_eq ?_)
  ring

theorem translated_sub_mem (hs : ∀ x ∈ s, x - x₀ ∈ box n) (x : Site) (hx : x ∈ s)
    (y : Site) (hy : y ∈ s) : y - x ∈ box (2*n) := by
  have hx' := hs x hx
  have hy' := hs y hy
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply] at hx' hy' ⊢
  intro i
  have := hx' i
  have := hy' i
  omega

theorem variance_le_of_box (hν : IsFreeBoundaryState betaChi ν) (hℓ : 1 ≤ ℓ)
    (hK : 0 ≤ K) (hs : ∀ x ∈ s, x - x₀ ∈ box ⌊ℓ⌋₊)
    (hw : ∀ x ∈ s, |w x| ≤ K * (Real.sqrt (ℓ ^ 3 * boxSum ν (2 * ⌊ℓ⌋₊)))⁻¹) :
    variance ν s w ≤ 27 * K ^ 2 := by
  have hp := zero_lt_one.trans_le hℓ
  have hb := Threshold.boxSum_pos hν (2 * ⌊ℓ⌋₊)
  refine (variance_le_card hν (translated_sub_mem hs) (by positivity) hw).trans
    ((mul_le_mul_of_nonneg_right (translated_card_le hℓ hs) (by positivity)).trans_eq ?_)
  rw [mul_pow K, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Signal
end
