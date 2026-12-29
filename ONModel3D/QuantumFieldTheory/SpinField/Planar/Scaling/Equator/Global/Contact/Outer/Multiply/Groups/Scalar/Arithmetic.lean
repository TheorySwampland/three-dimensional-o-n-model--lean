module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strong magnetic scalar limits are preserved by multiplication and by bounded
real transformations with a square or mean absolute modulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Scalar

open Critical Filter MeasureTheory Set
open Plane.Bridge (Config)
open scoped Topology

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {ν : Measure Config} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f F : ι → Config → ℝ}

private theorem map_interval (hf : Scalar ρ μ π g j V f)
    (hπ : ∀ n, MeasurePreserving (π n) ρ ν) (hg : MeasurePreserving g ρ μ.toMeasure)
    (hm : ∀ p, MemLp (f p) 2 ν) {a b : ℝ} (hab : a ≤ b) (hB : ∀ p σ, f p σ ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {M A B : ℝ}
    (hφb : ∀ x ∈ Icc a b, |φ x| ≤ M)
    (hmod : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (φ x - φ y)^2 ≤ A * |x-y| + B * (x-y)^2) :
    Scalar ρ μ π g j V (fun p σ => φ (f p σ)) := by
  obtain ⟨u,hu,hui,huB,huT⟩ := bounded_limit hf hπ hg hm hab hB
  have huφ : MemLp (φ ∘ u) 2 μ.toMeasure :=
    MemLp.of_bound (hφ.comp hu).aestronglyMeasurable M (.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact hφb _ (huB ω))
  apply of_limit hg huφ
  have hL := mean_abs_tendsto hπ hg hm hui huT
  have hlim := (hL.const_mul A).add (huT.const_mul B)
  rw [mul_zero,mul_zero,zero_add] at hlim
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun p => ?_) hlim
  have hp := (hm p).comp_measurePreserving (hπ (j p))
  have hE := hp.sub (hui.comp_measurePreserving hg)
  have hpφ : MemLp (fun ξ => φ (f p (π (j p) ξ))) 2 ρ :=
    MemLp.of_bound (hφ.comp_aemeasurable hp.aemeasurable).aestronglyMeasurable M (.of_forall fun ξ => by
      rw [Real.norm_eq_abs]
      exact hφb _ (hB p (π (j p) ξ)))
  have hs := integral_mono (hpφ.sub (huφ.comp_measurePreserving hg)).integrable_sq
    (((hE.integrable one_le_two).abs.const_mul A).add (hE.integrable_sq.const_mul B))
    fun ξ => hmod _ (hB p (π (j p) ξ)) _ (huB (g ξ))
  rw [integral_add' ((hE.integrable one_le_two).abs.const_mul A) (hE.integrable_sq.const_mul B)] at hs
  simpa only [Function.comp_apply,Pi.sub_apply,integral_const_mul] using hs

private theorem sqrt_error {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ |x-y| := by
  by_cases he : x ≤ y
  · rw [abs_of_nonpos (sub_nonpos.mpr he)]
    nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,mul_nonneg (Real.sqrt_nonneg x)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt he))]
  have he' : y ≤ x := le_of_not_ge he
  rw [abs_of_nonneg (sub_nonneg.mpr he')]
  nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,mul_nonneg (Real.sqrt_nonneg y)
    (sub_nonneg.mpr (Real.sqrt_le_sqrt he'))]

theorem sqrt (hf : Scalar ρ μ π g j V f) (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hm : ∀ p, MemLp (f p) 2 ν)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p σ, 0 ≤ f p σ ∧ f p σ ≤ C) :
    Scalar ρ μ π g j V (fun p σ => Real.sqrt (f p σ)) := by
  refine map_interval hf hπ hg hm hC hb Real.continuous_sqrt.measurable
    (M := Real.sqrt C) (A := 1) (B := 0)
    (fun x hx => (abs_of_nonneg (Real.sqrt_nonneg x)).le.trans (Real.sqrt_le_sqrt hx.2))
    fun x hx y hy => ?_
  simpa only [one_mul,zero_mul,add_zero] using sqrt_error hx.1 hy.1

theorem inv_add (hf : Scalar ρ μ π g j V f) (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hm : ∀ p, MemLp (f p) 2 ν)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hb : ∀ p σ, 0 ≤ f p σ ∧ f p σ ≤ C) :
    Scalar ρ μ π g j V (fun p σ => (c + f p σ)⁻¹) := by
  let h (x : ℝ) := (c+x)⁻¹
  have hm' : Measurable h := (measurable_const.add measurable_id).inv
  change Scalar ρ μ π g j V (fun p σ => h (f p σ))
  refine map_interval hf hπ hg hm hC hb hm' (M := c⁻¹) (A := 0) (B := (c^2)⁻¹ ^ 2)
    (fun x hx => ?_) fun x hx y hy => ?_
  · change |(c+x)⁻¹| ≤ c⁻¹
    have hpos := add_pos_of_pos_of_nonneg hc hx.1
    rw [abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact inv_anti₀ hc (le_add_of_nonneg_right hx.1)
  have hposx := add_pos_of_pos_of_nonneg hc hx.1
  have hposy := add_pos_of_pos_of_nonneg hc hy.1
  have hden : c^2 ≤ (c+x)*(c+y) := by
    simpa only [pow_two] using mul_le_mul (le_add_of_nonneg_right hx.1)
      (le_add_of_nonneg_right hy.1) hc.le hposx.le
  have herr : |h x - h y| ≤ |x-y| / c^2 := by
    change |(c+x)⁻¹ - (c+y)⁻¹| ≤ _
    rw [← one_div,← one_div,div_sub_div 1 1 hposx.ne' hposy.ne',abs_div,
      abs_of_nonneg (mul_nonneg hposx.le hposy.le)]
    simp only [one_mul,mul_one]
    rw [show c + y - (c + x) = y-x by ring,abs_sub_comm y x]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
  have hs := pow_le_pow_left₀ (abs_nonneg _) herr (2 : ℕ)
  simpa only [zero_mul,mul_zero,zero_add,div_eq_mul_inv,mul_pow,sq_abs,mul_comm] using hs

theorem mul (hf : Scalar ρ μ π g j V f) (hF : Scalar ρ μ π g j V F)
    (hπ : ∀ n, MeasurePreserving (π n) ρ ν) (hg : MeasurePreserving g ρ μ.toMeasure)
    (hm : ∀ p, MemLp (f p) 2 ν) (hM : ∀ p, MemLp (F p) 2 ν)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ p σ, |f p σ| ≤ C) (hB : ∀ p σ, |F p σ| ≤ D) :
    Scalar ρ μ π g j V (fun p σ => f p σ * F p σ) := by
  obtain ⟨x,hxm,hxi,hxb,hx⟩ := bounded_limit hf hπ hg hm (neg_le_self hC)
    fun p σ => abs_le.mp (hb p σ)
  obtain ⟨y,hym,hyi,hyb,hy⟩ := bounded_limit hF hπ hg hM (neg_le_self hD)
    fun p σ => abs_le.mp (hB p σ)
  have hxy : MemLp (fun ω => x ω * y ω) 2 μ.toMeasure :=
    MemLp.of_bound (hxm.mul hym).aestronglyMeasurable (C*D) (.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (abs_le.mpr (hxb ω)) (abs_le.mpr (hyb ω)) (abs_nonneg _) hC)
  apply of_limit hg hxy
  have hlim := (hy.const_mul (2*C^2)).add (hx.const_mul (2*D^2))
  rw [mul_zero,mul_zero,zero_add] at hlim
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun p => ?_) hlim
  have hp := (hm p).comp_measurePreserving (hπ (j p))
  have hP := (hM p).comp_measurePreserving (hπ (j p))
  have ht := hP.sub (hyi.comp_measurePreserving hg)
  have hs := hp.sub (hxi.comp_measurePreserving hg)
  have hpr : MemLp (fun ξ => f p (π (j p) ξ) * F p (π (j p) ξ)) 2 ρ :=
    MemLp.of_bound (hp.aestronglyMeasurable.mul hP.aestronglyMeasurable) (C*D)
      (.of_forall fun ξ => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hb p _) (hB p _) (abs_nonneg _) hC)
  have herr (ξ : Ξ) :
      (f p (π (j p) ξ) * F p (π (j p) ξ) - x (g ξ) * y (g ξ))^2 ≤
        (2*C^2)*(F p (π (j p) ξ)-y (g ξ))^2 + (2*D^2)*(f p (π (j p) ξ)-x (g ξ))^2 := by
    let u := f p (π (j p) ξ)
    let v := F p (π (j p) ξ)
    let x₀ := x (g ξ)
    let y₀ := y (g ξ)
    change (u*v - x₀*y₀)^2 ≤ (2*C^2)*(v-y₀)^2 + (2*D^2)*(u-x₀)^2
    have hu : u^2 ≤ C^2 := sq_le_sq.mpr ((hb p _).trans_eq (abs_of_nonneg hC).symm)
    have hy₀ : y₀^2 ≤ D^2 := sq_le_sq.mpr
      ((abs_le.mpr (hyb (g ξ))).trans_eq (abs_of_nonneg hD).symm)
    calc
      _ = (u*(v-y₀) + (u-x₀)*y₀)^2 := by ring
      _ ≤ 2*(u*(v-y₀))^2 + 2*((u-x₀)*y₀)^2 := by
        nlinarith only [sq_nonneg (u*(v-y₀) - (u-x₀)*y₀)]
      _ ≤ _ := by
        rw [mul_pow,mul_pow,mul_comm ((u-x₀)^2),mul_assoc,mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) zero_le_two)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy₀ (sq_nonneg _)) zero_le_two)
  have hb' := integral_mono (hpr.sub (hxy.comp_measurePreserving hg)).integrable_sq
    ((ht.integrable_sq.const_mul (2*C^2)).add (hs.integrable_sq.const_mul (2*D^2))) herr
  rw [integral_add' (ht.integrable_sq.const_mul (2*C^2)) (hs.integrable_sq.const_mul (2*D^2))] at hb'
  simpa only [Pi.sub_apply,Function.comp_apply,integral_const_mul] using hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Scalar
end
