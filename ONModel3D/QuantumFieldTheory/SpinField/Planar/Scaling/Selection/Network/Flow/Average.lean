module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Symbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrals of quantities whose kernel has a mass that grows with the
parameter. The growth becomes a part of the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]

/-- Multiply a weight by a positive function without exponential growth. -/
def Weight.grow (c : Weight P) (A : P → ℝ) (hA : Measurable A) (hA' : ∀ p, 0 < A p) : Weight P :=
  ⟨fun p => c.amp p * A p,c.size,c.amp_measurable.mul hA,c.size_measurable,
    fun p => mul_pos (c.pos p) (hA' p)⟩

/-- The mass of the kernel at a parameter is bounded by the growth. -/
def Fair (μ : Measure Y) (g : P × Y → ℝ) (A : P → ℝ) (K : ℝ) (p : P) : Prop :=
  ∫⁻ y, ‖g (p,y)‖ₑ ∂μ ≤ ENNReal.ofReal (K * A p)

variable {μ : Measure Y} [SFinite μ] {g : P × Y → ℝ} {A : P → ℝ} {K : ℝ}

theorem measurableSet_fair (hg : Measurable g) (hA : Measurable A) :
    MeasurableSet {p | Fair μ g A K p} :=
  measurableSet_le hg.eNorm.lintegral_prod_right' (hA.const_mul K).ennreal_ofReal

open scoped Classical in
/-- The kernel relative to its growth, where the mass is bounded. -/
def fairKernel (μ : Measure Y) (g : P × Y → ℝ) (A : P → ℝ) (K : ℝ) (q : P × Y) : ℝ :=
  if Fair μ g A K q.1 then g q / A q.1 else 0

theorem measurable_fairKernel (hg : Measurable g) (hA : Measurable A) :
    Measurable (fairKernel μ g A K) :=
  Measurable.ite (measurable_fst (measurableSet_fair hg hA)) (hg.div (hA.comp measurable_fst))
    measurable_const

omit [SFinite μ] in
theorem Fair.integrable (hg : Measurable g) {p : P} (h : Fair μ g A K p) :
    Integrable (fun y => g (p,y)) μ :=
  ⟨(hg.comp measurable_prodMk_left).aestronglyMeasurable,h.trans_lt ENNReal.ofReal_lt_top⟩

omit [SFinite μ] in
theorem fairKernel_integrable (hg : Measurable g) (p : P) :
    Integrable (fun y => fairKernel μ g A K (p,y)) μ := by
  by_cases h : Fair μ g A K p
  · have he : (fun y => fairKernel μ g A K (p,y)) = fun y => g (p,y) / A p :=
      funext fun y => ite_eq_left h
    rw [he]
    exact (h.integrable hg).div_const _
  · have he : (fun y => fairKernel μ g A K (p,y)) = fun _ => 0 := funext fun y => ite_eq_right h
    rw [he]
    exact integrable_zero _ _ _

omit [SFinite μ] in
open scoped Classical in
theorem fairKernel_bound (hg : Measurable g) (hK : 0 ≤ K) (hA : ∀ p, 0 < A p) (p : P) :
    ∫ y, |fairKernel μ g A K (p,y)| ∂μ ≤ K := by
  by_cases h : Fair μ g A K p
  · have he : (fun y => |fairKernel μ g A K (p,y)|) = fun y => ‖g (p,y)‖ / A p := funext fun y => by
      change |if Fair μ g A K p then g (p,y) / A p else 0| = _
      rw [ite_eq_left h,abs_div,abs_of_pos (hA p),Real.norm_eq_abs]
    rw [he,integral_div,div_le_iff₀ (hA p)]
    rw [integral_norm_eq_lintegral_eNorm (h.integrable hg).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK (hA p).le) h
  · have he : (fun y => |fairKernel μ g A K (p,y)|) = fun _ => 0 := funext fun y => by
      change |if Fair μ g A K p then g (p,y) / A p else 0| = _
      rw [ite_eq_right h,abs_zero]
    rw [he,integral_zero]
    exact hK

namespace Symbol

variable {A' B b C : ℝ} {hb : 0 < b} {o : Sheet A' B b}

/-- Integrate a quantity against a kernel with growing mass. Parameters
where the mass is too large are dropped. -/
def average (μ : Measure Y) [SFinite μ] (S : Symbol C hb o (P × Y)) (c : Weight P)
    (h : S.weight = c.pull Prod.fst measurable_fst) (hg : Measurable g) (hA : Measurable A)
    (hA' : ∀ p, 0 < A p) (hK : 0 ≤ K) : Symbol C hb o P :=
  (S.integral μ c h (fairKernel μ g A K) (measurable_fairKernel hg hA) hK
    (fairKernel_integrable hg) (fairKernel_bound hg hK hA')).rescale (c.grow A hA hA') A hA zero_le_one

theorem average_form (S : Symbol C hb o (P × Y)) (c : Weight P)
    (h : S.weight = c.pull Prod.fst measurable_fst) (hg : Measurable g) (hA : Measurable A)
    (hA' : ∀ p, 0 < A p) (hK : 0 ≤ K) (V : Family → ℝ) {p : P} (hp : Fair μ g A K p) :
    (S.average μ c h hg hA hA' hK).form V p = ∫ y, g (p,y) * S.form V (p,y) ∂μ := by
  classical
  have h₁ : Weight.trim c (c.grow A hA hA') A 1 p = A p := by
    refine ite_eq_left ?_
    change |A p| * c.amp p * Real.exp (max 0 (c.size p - c.size p)) ≤ 1 * (c.amp p * A p)
    rw [sub_self,max_self,Real.exp_zero,mul_one,abs_of_pos (hA' p),one_mul,mul_comm]
  change Weight.trim c (c.grow A hA hA') A 1 p * (∫ y, fairKernel μ g A K (p,y) * S.form V (p,y) ∂μ) = _
  rw [h₁,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change A p * ((if Fair μ g A K p then g (p,y) / A p else 0) * _) = _
  rw [ite_eq_left hp]
  have := (hA' p).ne'
  field_simp

end Symbol

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
