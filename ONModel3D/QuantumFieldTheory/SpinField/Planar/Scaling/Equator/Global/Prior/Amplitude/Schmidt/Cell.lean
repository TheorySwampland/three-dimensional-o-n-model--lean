module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Nuclear
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Kernels compressed to finitely many cells

The compression pairs a kernel with normalized indicator functions of the
cells. It does not increase the mean square, and empty cells contribute zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open MeasureTheory Set Matrix

variable {Ω α : Type*} [MeasurableSpace Ω] {m : Measure Ω} {f : Ω → ℝ}

theorem square_integral_le [IsFiniteMeasure m] (hf : Integrable f m)
    (hq : Integrable (fun z => f z ^ 2) m) :
    (∫ z, f z ∂m)^2 ≤ m.real univ * ∫ z, f z ^ 2 ∂m := by
  rcases (measureReal_nonneg (μ := m) (s := univ)).eq_or_lt with h | h
  · have hm : m = 0 := Measure.measure_univ_eq_zero.mp
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm)
    simp [hm]
  have hn : 0 ≤ ∫ z, (m.real univ * f z - ∫ w, f w ∂m)^2 ∂m := integral_nonneg fun _ => sq_nonneg _
  have he : (∫ z, (m.real univ * f z - ∫ w, f w ∂m)^2 ∂m) =
      m.real univ * (m.real univ * (∫ z, f z ^ 2 ∂m) - (∫ z, f z ∂m)^2) := by
    have hp : (fun z => (m.real univ * f z - ∫ w, f w ∂m)^2) = fun z =>
        (m.real univ)^2 * f z ^ 2 - (2 * m.real univ * ∫ w, f w ∂m) * f z + (∫ w, f w ∂m)^2 := by
      ext z; ring
    have ha := (hq.const_mul ((m.real univ)^2)).sub (hf.const_mul (2 * m.real univ * ∫ w, f w ∂m))
    rw [hp,integral_add (f := fun z => (m.real univ)^2 * f z ^ 2 -
        (2 * m.real univ * ∫ w, f w ∂m) * f z) ha (integrable_const _),
      integral_sub (hq.const_mul _) (hf.const_mul _),integral_const_mul,integral_const_mul,
      integral_const,smul_eq_mul]
    ring
  rw [he] at hn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn h)

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {p : Ω → α}

def cell (m : Measure Ω) (p : Ω → α) (f : Ω → ℝ) (a : α) : ℝ :=
  (∫ z in p ⁻¹' {a}, f z ∂m) / √(m.real (p ⁻¹' {a}))

theorem sum_cells (hp : Measurable p) (hf : Integrable f m) :
    ∑ a, ∫ z in p ⁻¹' {a}, f z ∂m = ∫ z, f z ∂m := by
  rw [← integral_iUnion_fintype (fun a => hp (measurableSet_singleton a)) ?_
    fun _ => hf.integrableOn]
  · rw [← preimage_iUnion,iUnion_of_singleton,preimage_univ,setIntegral_univ]
  exact fun a b hab => (disjoint_singleton.mpr hab).preimage p

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem cell_sq_le [IsFiniteMeasure m] (hf : Integrable f m)
    (hq : Integrable (fun z => f z ^ 2) m) (a : α) :
    cell m p f a ^ 2 ≤ ∫ z in p ⁻¹' {a}, f z ^ 2 ∂m := by
  rw [cell,div_pow,Real.sq_sqrt measureReal_nonneg]
  have h := square_integral_le (m := m.restrict (p ⁻¹' {a})) hf.integrableOn hq.integrableOn
  rw [measureReal_restrict_apply_univ] at h
  exact div_le_of_le_mul₀ measureReal_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (h.trans_eq (mul_comm _ _))

theorem sum_cell_sq_le [IsFiniteMeasure m] (hp : Measurable p) (hf : Integrable f m)
    (hq : Integrable (fun z => f z ^ 2) m) : ∑ a, cell m p f a ^ 2 ≤ ∫ z, f z ^ 2 ∂m := by
  rw [← sum_cells hp hq]
  exact Finset.sum_le_sum fun a _ => cell_sq_le hf hq a

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem root_mul_cell [IsFiniteMeasure m] (a : α) :
    √(m.real (p ⁻¹' {a})) * cell m p f a = ∫ z in p ⁻¹' {a}, f z ∂m := by
  rcases (measureReal_nonneg (μ := m) (s := p ⁻¹' {a})).eq_or_lt with h | h
  · rw [← h,Real.sqrt_zero,zero_mul,
      Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm),
      integral_zero_measure]
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne'

theorem sum_root_sq [IsProbabilityMeasure m] (hp : Measurable p) :
    ∑ a, √(m.real (p ⁻¹' {a})) * √(m.real (p ⁻¹' {a})) = 1 := by
  simp only [Real.mul_self_sqrt measureReal_nonneg]
  have h := sum_cells (m := m) (f := fun _ => 1) hp (integrable_const _)
  simpa using h

section Compress

variable {X Y ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {μ : Measure X} {ν : Measure Y} {q : X → ι} {r : Y → κ} {K K' : X → Y → ℝ}

def compress (μ : Measure X) (ν : Measure Y) (q : X → ι) (r : Y → κ) (K : X → Y → ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j => (∫ x in q ⁻¹' {i}, ∫ y in r ⁻¹' {j}, K x y ∂ν ∂μ) /
    √(μ.real (q ⁻¹' {i}) * ν.real (r ⁻¹' {j}))

omit [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
theorem preimage_pair (i : ι) (j : κ) :
    Prod.map q r ⁻¹' {(i,j)} = (q ⁻¹' {i}) ×ˢ (r ⁻¹' {j}) := by
  ext z
  simp [Prod.ext_iff]

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ] in
theorem compress_eq [SFinite μ] [SFinite ν]
    (hK : Integrable (fun z : X × Y => K z.1 z.2) (μ.prod ν)) (i : ι) (j : κ) :
    compress μ ν q r K i j = cell (μ.prod ν) (Prod.map q r) (fun z => K z.1 z.2) (i,j) := by
  rw [cell,preimage_pair,setIntegral_prod _ hK.integrableOn,measureReal_prod_prod]
  rfl

theorem pair_compress_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hq : Measurable q) (hr : Measurable r)
    (hK : Integrable (fun z : X × Y => K z.1 z.2) (μ.prod ν))
    (hK' : Integrable (fun z : X × Y => K' z.1 z.2) (μ.prod ν))
    (hs : Integrable (fun z : X × Y => (K z.1 z.2 - K' z.1 z.2)^2) (μ.prod ν)) :
    pair (compress μ ν q r K - compress μ ν q r K') (compress μ ν q r K - compress μ ν q r K') ≤
      ∫ z, (K z.1 z.2 - K' z.1 z.2)^2 ∂(μ.prod ν) := by
  refine le_trans (le_of_eq ?_) (sum_cell_sq_le (hq.prodMap hr) (hK.sub hK') hs)
  rw [pair,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,compress_eq hK,compress_eq hK',← sq]
  simp only [cell]
  rw [integral_sub hK.integrableOn hK'.integrableOn,sub_div]

end Compress

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
