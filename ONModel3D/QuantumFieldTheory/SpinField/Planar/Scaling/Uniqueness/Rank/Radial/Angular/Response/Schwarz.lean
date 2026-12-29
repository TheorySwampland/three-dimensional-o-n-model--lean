module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! # Quadratic response in the square-integrable regime

The absolute value of a reading on each copy gives an integrable
test on their product. Its square norm is the square of the cost on
one copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open MeasureTheory Filter
open scoped Topology
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

def cost (μ : Measure X) (f : X → ℝ) := ∫ x, (f x)^2 ∂μ

theorem cost_nonneg (μ : Measure X) (f : X → ℝ) : 0 ≤ cost μ f :=
  integral_nonneg fun _ => sq_nonneg _

theorem schwarz_integral (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x*g x ∂μ|^2 ≤ cost μ f * cost μ g := by
  have h := abs_integral_mul_le_sqrt hf.integrable_sq hg.integrable_sq
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ?_
  change (Real.sqrt (cost μ f) * Real.sqrt (cost μ g)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (cost_nonneg μ f), Real.sq_sqrt (cost_nonneg μ g)]

theorem vanish {I : Type*} {l : Filter I} {u v : I → X → ℝ} {M : ℝ}
    (hu : ∀ᶠ i in l, MemLp (u i) 2 μ ∧ cost μ (u i) ≤ M)
    (hv : ∀ᶠ i in l, MemLp (v i) 2 μ)
    (ht : Tendsto (fun i => cost μ (v i)) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, u i x * v i x ∂μ) l (𝓝 0) := by
  have hh : Tendsto (fun i => Real.sqrt (M * cost μ (v i))) l (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (ht.const_mul M).sqrt
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [hu, hv] with i hi hj
  rw [Real.norm_eq_abs]
  exact Real.le_sqrt_of_sq_le ((schwarz_integral hi.1 hj).trans
    (mul_le_mul_of_nonneg_right hi.2 (cost_nonneg _ _)))

variable [IsFiniteMeasure μ] {M C : ℝ} {K : X × X → ℝ}

theorem schwarz (hC : 0 ≤ C) (hf : MemLp f 2 μ) (hK : MemLp K 2 (μ.prod μ))
    (hk : cost (μ.prod μ) K ≤ C^2)
    (h : (cost μ f)^2 ≤ M^2 * ∫ z, |f z.1| * |f z.2| * K z ∂μ.prod μ) :
    cost μ f ≤ M^2*C := by
  let F (z : X × X) := |f z.1| * |f z.2|
  have hm : MemLp F 2 (μ.prod μ) := by
    have hi : Integrable f μ := hf.integrable (by norm_num)
    apply (memLp_two_iff_integrable_sq
      (((hi.comp_fst μ).abs.aestronglyMeasurable).mul
        ((hi.comp_snd μ).abs.aestronglyMeasurable))).mpr
    simpa only [Pi.mul_apply, mul_pow, sq_abs] using hf.integrable_sq.mul_prod hf.integrable_sq
  have he : cost (μ.prod μ) F = cost μ f ^ 2 := by
    simp only [cost, F, mul_pow, sq_abs]
    rw [integral_prod_mul (fun x => f x ^ 2) (fun y => f y ^ 2), sq]
  have hle : (∫ z, F z * K z ∂μ.prod μ) ≤ cost μ f * C := by
    apply (le_abs_self _).trans
    apply le_of_sq_le_sq _ (mul_nonneg (cost_nonneg _ _) hC)
    rw [mul_pow]
    have hs := schwarz_integral hm hK
    rw [he] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hk (sq_nonneg _))
  rcases (cost_nonneg μ f).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg (sq_nonneg _) hC
  apply le_of_mul_le_mul_left _ hz
  rw [← sq, mul_left_comm (cost μ f)]
  exact h.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg M))

theorem response_bound (hC : 0 ≤ C) (hf : Measurable f) (hf' : ∃ D, ∀ x, |f x| ≤ D)
    (hK : MemLp K 2 (μ.prod μ)) (hk : cost (μ.prod μ) K ≤ C^2)
    (h : ∀ w : X → ℝ, Measurable w → (∃ D, ∀ x, |w x| ≤ D) →
      |∫ x, f x * w x ∂μ|^2 ≤ M^2 * ∫ z, |w z.1| * |w z.2| * K z ∂μ.prod μ) :
    cost μ f ≤ M^2*C := by
  have ht := h f hf hf'
  obtain ⟨D,hD⟩ := hf'
  have hi : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable D
    (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hD x))
  apply schwarz hC hi hK hk
  rw [sq_abs] at ht
  simpa only [cost,sq] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
