module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Fit

import Mathlib.MeasureTheory.Function.Floor

/-! Finite quantization of a bounded real predictor leaves its
quadratic objective uniformly close to the original one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

theorem quantize {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (r : ℝ → Fin n) (f : Fin n → ℝ), Measurable r ∧
      (∀ i, f i ∈ Set.Icc (0:ℝ) 1) ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |x - f (r x)| < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hp : 0 < (m:ℝ) := (one_div_pos.mpr hε).trans hm
  let u : ℕ → Fin (m+1) := fun n => ⟨min n m,Nat.lt_succ_of_le (min_le_right ..)⟩
  let r := fun x : ℝ => u ⌊x*m⌋₊
  let f := fun k : Fin (m+1) => (k.val:ℝ)/m
  refine ⟨m+1,r,f,(measurable_of_countable u).comp
    (measurable_id.mul measurable_const).nat_floor,fun k => ?_,fun x hx => ?_⟩
  · exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,(div_le_one hp).mpr
      (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt))⟩
  have h₁ := Nat.floor_le (mul_nonneg hx.1 hp.le)
  have h₂ := Nat.lt_floor_add_one (x*(m:ℝ))
  have h₃ : ⌊x*m⌋₊ ≤ m := Nat.cast_le (α := ℝ) |>.mp
    (h₁.trans (mul_le_of_le_one_left hp.le hx.2))
  change |x - (min ⌊x*m⌋₊ m : ℕ) / (m:ℝ)| < ε
  rw [min_eq_left h₃,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr h₁))]
  rw [sub_lt_comm,← mul_lt_mul_iff_left₀ hp,div_mul_cancel₀ _ hp.ne']
  linarith only [h₂,(div_lt_iff₀ hε).mp hm]

variable {I : Type*} {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
  {X Y : (I → ℝ) → ℝ} {ε : ℝ}

theorem fit_close (F : Decision I)
    (hx : Measurable X) (hy : Measurable Y) (hx' : ∀ x, X x ∈ Set.Icc (0:ℝ) 1)
    (hy' : ∀ x, Y x ∈ Set.Icc (0:ℝ) 1) (he : ∀ x, |X x - Y x| < ε) :
    fit μ F X ≤ fit μ F Y + 4*ε := by
  have hi (Z : (I → ℝ) → ℝ) (hz : Measurable Z) (h : ∀ x, Z x ∈ Set.Icc (0:ℝ) 1) :
      Integrable (fun x => F.read x * Z x) μ ∧ Integrable (fun x => Z x * Z x) μ := by
    have hb : ∀ᵐ x ∂μ, ‖Z x‖ ≤ 1 := .of_forall fun x =>
      (Real.norm_of_nonneg (h x).1).trans_le (h x).2
    have ht := Integrable.of_bound hz.aestronglyMeasurable 1 hb
    exact ⟨(F.first μ).mul_bdd hz.aestronglyMeasurable hb,ht.mul_bdd hz.aestronglyMeasurable hb⟩
  obtain ⟨h₁,h₂⟩ := hi _ hx hx'
  obtain ⟨h₃,h₄⟩ := hi _ hy hy'
  have hc : Integrable (fun _ : I → ℝ => 4*ε) μ := integrable_const _
  have ht := integral_mono ((h₁.const_mul 2).sub (h₂))
    (((h₃.const_mul 2).sub h₄).add hc) fun x => by
      change 2 * (F.read x * X x) - X x * X x ≤ 2 * (F.read x * Y x) - Y x * Y x + 4 * ε
      have hu : |2 * F.read x - X x - Y x| ≤ 4 := by
        apply abs_le.mpr
        constructor <;> linarith only [(F.bound x).1,(F.bound x).2,(hx' x).1,(hx' x).2,
          (hy' x).1,(hy' x).2]
      have hv := (le_abs_self ((2 * F.read x - X x - Y x) * (X x - Y x))).trans
        ((abs_mul ..).trans_le (mul_le_mul hu (he x).le (abs_nonneg _) (by norm_num)))
      linarith only [hv]
  rw [integral_sub' (h₁.const_mul 2) h₂,integral_add' ((h₃.const_mul 2).sub h₄) hc,
    integral_sub' (h₃.const_mul 2) h₄,integral_const_mul,integral_const_mul,integral_const,
    probReal_univ,one_smul] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
