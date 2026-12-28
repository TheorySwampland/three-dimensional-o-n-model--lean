module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Table
import Mathlib.Algebra.Order.Chebyshev

/-! Fourth moments permit the passage from a mean absolute error
to an ordinary square norm at a fixed physical cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {C D : ℝ}

structure Fourth (P : Measure Ω) (X : Ω → ℝ) (C : ℝ) : Prop where
  measurable : Measurable X
  integrable : Integrable (fun ω => X ω ^ 4) P
  le : (∫ ω, X ω ^ 4 ∂P) ≤ C

namespace Fourth

omit [IsProbabilityMeasure P] in
theorem mono (h : Fourth P X C) (hl : C ≤ D) : Fourth P X D :=
  ⟨h.measurable,h.integrable,h.le.trans hl⟩

omit [IsProbabilityMeasure P] in
theorem nonneg (h : Fourth P X C) : 0 ≤ C :=
  (integral_nonneg fun _ => by positivity).trans h.le

theorem zero (hc : 0 ≤ C) : Fourth P (fun _ => 0) C :=
  ⟨measurable_const,integrable_const _,by simpa using hc⟩

omit [IsProbabilityMeasure P] in
theorem mul (h : Fourth P X C) {a : ℝ} (ha : |a| ≤ D) :
    Fourth P (fun ω => a * X ω) (D^4*C) := by
  refine ⟨measurable_const.mul h.measurable,?_,?_⟩
  · simp only [mul_pow]
    exact h.integrable.const_mul _
  · simp only [mul_pow,integral_const_mul]
    have he : a^4 ≤ D^4 := by
      rw [← Even.pow_abs (show Even 4 by decide)]
      exact pow_le_pow_left₀ (abs_nonneg _) ha _
    exact mul_le_mul he h.le (integral_nonneg fun _ => by positivity) (by positivity)

private theorem binomial (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have he := (show Even 4 by decide).convexOn_pow.2 (Set.mem_univ (2*a)) (Set.mem_univ (2*b))
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*(2*a)+1/2*(2*b) = a+b by ring] at he
  exact he.trans_eq (by ring)

omit [IsProbabilityMeasure P] in
theorem add (h : Fourth P X C) (g : Fourth P Y D) :
    Fourth P (fun ω => X ω + Y ω) (8*(C+D)) := by
  have hm := h.measurable.add g.measurable
  have hi := (h.integrable.add g.integrable).const_mul (8:ℝ)
  have ht (ω) : (X ω + Y ω)^4 ≤ 8*(X ω^4 + Y ω^4) := binomial _ _
  have hf : Integrable (fun ω => (X ω + Y ω)^4) P :=
    hi.mono_nonneg (hm.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall ht)
  refine ⟨hm,hf,(integral_mono hf hi ht).trans ?_⟩
  rw [integral_const_mul,integral_add' h.integrable g.integrable]
  exact mul_le_mul_of_nonneg_left (add_le_add h.le g.le) (by norm_num)

omit [IsProbabilityMeasure P] in
theorem sub (h : Fourth P X C) (g : Fourth P Y D) :
    Fourth P (fun ω => X ω - Y ω) (8*(C+D)) := by
  have he : Fourth P (fun ω => -Y ω) D := by
    simpa only [neg_one_mul,one_pow,one_mul] using g.mul (by norm_num : |(-1:ℝ)| ≤ 1)
  simpa only [sub_eq_add_neg] using h.add he

omit [IsProbabilityMeasure P] in
theorem sum {J : Type} [Fintype J] {Z : J → Ω → ℝ} (h : ∀ j, Fourth P (Z j) C) :
    Fourth P (fun ω => ∑ j, Z j ω) ((Fintype.card J:ℝ)^4 * C) := by
  have hm := Finset.measurable_fun_sum Finset.univ fun j _ => (h j).measurable
  have hi := (integrable_finsetSum Finset.univ (fun j _ => (h j).integrable)).const_mul
    ((Fintype.card J:ℝ)^3)
  have hb (ω) : (∑ j, Z j ω)^4 ≤ (Fintype.card J:ℝ)^3 * ∑ j, (Z j ω)^4 := by
    rw [← Even.pow_abs (show Even 4 by decide)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 4).trans ?_
    simpa only [Finset.card_univ, Even.pow_abs (show Even 4 by decide)] using
      (pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun j => |Z j ω|)
        (fun _ _ => abs_nonneg _) 3)
  have hf : Integrable (fun ω => (∑ j, Z j ω)^4) P :=
    hi.mono_nonneg (hm.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hb)
  refine ⟨hm,hf,(integral_mono hf hi hb).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => (h j).integrable)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => (h j).le)) (by positivity : 0 ≤ (Fintype.card J:ℝ)^3)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end Fourth

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
