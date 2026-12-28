module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Clip
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Square means of finite sums of products

Products of functions bounded by one change by at most the sum of the changes
of the factors. A function which is an admissible test for its own error is
not larger than the approximated function. A clipped function is close to the
original one by its fourth moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble

open MeasureTheory Stress.Fixed.Construction
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {f g Z Q V : Ω → ℝ} {e : ℝ}

/-- The root of the square mean. -/
def size (ρ : Measure Ω) (f : Ω → ℝ) : ℝ := √(∫ ω, f ω ^ 2 ∂ρ)

theorem size_nonneg (ρ : Measure Ω) (f : Ω → ℝ) : 0 ≤ size ρ f := Real.sqrt_nonneg _

theorem size_sq (ρ : Measure Ω) (f : Ω → ℝ) : size ρ f ^ 2 = ∫ ω, f ω ^ 2 ∂ρ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem pair_eq (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ ω, f ω * g ω ∂ρ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂, Real.inner_apply, mul_comm]

theorem size_eq (hf : MemLp f 2 ρ) : ‖hf.toLp f‖ = size ρ f := by
  rw [size, ← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, pair_eq hf hf]
  simp only [sq]

theorem pair_le (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    |∫ ω, f ω * g ω ∂ρ| ≤ size ρ f * size ρ g := by
  rw [← pair_eq hf hg, ← size_eq hf, ← size_eq hg]
  exact abs_real_inner_le_norm _ _

theorem size_add (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    size ρ (fun ω => f ω + g ω) ≤ size ρ f + size ρ g := by
  have h := norm_add_le (hf.toLp f) (hg.toLp g)
  rwa [← MemLp.toLp_add, size_eq, size_eq, size_eq] at h

theorem size_mul (c : ℝ) (f : Ω → ℝ) : size ρ (fun ω => c * f ω) = |c| * size ρ f := by
  simp only [size, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem size_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 ρ) :
    size ρ (fun ω => ∑ i ∈ s, f i ω) ≤ ∑ i ∈ s, size ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact (size_add (hf i (Finset.mem_insert_self i s)) (memLp_finsetSum s hs)).trans
      (add_le_add le_rfl (ih hs))

theorem size_mono (hg : MemLp g 2 ρ) (h : ∀ ω, |f ω| ≤ |g ω|) : size ρ f ≤ size ρ g :=
  Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hg.integrable_sq
    (.of_forall fun ω => sq_le_sq.mpr (h ω)))

/-- Products of numbers bounded by one. -/
theorem product_change {ι : Type*} (s : Finset ι) {a b : ι → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (hb : ∀ i, |b i| ≤ 1) : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : |∏ i ∈ s, b i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hb i
    have he : a i * ∏ i ∈ s, a i - b i * ∏ i ∈ s, b i =
        a i * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a i - b i) * ∏ i ∈ s, b i := by ring
    rw [he, add_comm |a i - b i|]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hp

/-- The square mean of the change of a finite sum of finite products. -/
theorem table_change [IsFiniteMeasure ρ] {N m : ℕ} {A B : Fin N → Fin m → Ω → ℝ}
    (hA : ∀ s i, Measurable (A s i)) (hB : ∀ s i, Measurable (B s i))
    (ha : ∀ s i ω, |A s i ω| ≤ 1) (hb : ∀ s i ω, |B s i ω| ≤ 1)
    (h : ∀ s i, size ρ (fun ω => A s i ω - B s i ω) ≤ e) :
    size ρ (fun ω => ∑ s, ∏ i, A s i ω - ∑ s, ∏ i, B s i ω) ≤ N * (m * e) := by
  have hd (s i) : MemLp (fun ω => |A s i ω - B s i ω|) 2 ρ := by
    refine MemLp.of_bound (continuous_abs.measurable.comp
      ((hA s i).sub (hB s i))).aestronglyMeasurable 2 (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans ((add_le_add (ha s i ω) (hb s i ω)).trans_eq one_add_one_eq_two)
  have hD : MemLp (fun ω => ∑ s, ∑ i, |A s i ω - B s i ω|) 2 ρ :=
    memLp_finsetSum _ fun s _ => memLp_finsetSum _ fun i _ => hd s i
  refine (size_mono hD fun ω => ?_).trans ?_
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun s _ =>
      product_change _ (fun i => ha s i ω) fun i => hb s i ω) (le_abs_self _))
  · refine (size_sum _ fun s _ => memLp_finsetSum _ fun i _ => hd s i).trans ?_
    have h₁ (s) : size ρ (fun ω => ∑ i, |A s i ω - B s i ω|) ≤ m * e := by
      refine (size_sum _ fun i _ => hd s i).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
        (by simp : ∑ _i : Fin m, e = m * e))
      simpa only [size, sq_abs] using h s i
    exact (Finset.sum_le_sum fun s _ => h₁ s).trans_eq (by simp)

/-- An approximation which may be tested against itself is not larger. -/
theorem self_test (hV : MemLp V 2 ρ) (hQ : MemLp Q 2 ρ) (he : 0 ≤ e)
    (h : |∫ ω, V ω * (Q ω - V ω) ∂ρ| ≤ e * size ρ V) : size ρ V ≤ size ρ Q + e := by
  rcases (size_nonneg ρ V).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact add_nonneg (size_nonneg _ _) he
  have h₁ : (∫ ω, V ω * (Q ω - V ω) ∂ρ) = (∫ ω, V ω * Q ω ∂ρ) - size ρ V ^ 2 := by
    have hi : Integrable (fun ω => V ω * Q ω) ρ := hV.integrable_mul hQ
    rw [size_sq, ← integral_sub hi hV.integrable_sq]
    exact integral_congr_ae (.of_forall fun ω => by ring)
  have h₂ := (le_abs_self _).trans (pair_le hV hQ)
  have h₃ := (abs_le.mp h).1
  rw [h₁] at h₃
  refine le_of_mul_le_mul_left ?_ h₀
  linarith only [h₂, h₃]

theorem clip_le {l : ℝ} (hl : 0 < l) (x : ℝ) : |x - Trim.clip l x| ≤ |x ^ 2 / l| := by
  rw [Trim.clip_error hl.le, Trim.excess, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / l)]
  by_cases h : l < |x|
  · simp only [ite_eq_left h, mul_one]
    rw [le_div_iff₀ hl, ← sq_abs x, sq]
    exact mul_le_mul (sub_le_self _ hl.le) h.le hl.le (abs_nonneg _)
  · simp only [ite_eq_right h, mul_zero, sub_zero]
    positivity

/-- The fourth moment controls the error of a truncation. -/
theorem clip_size {l B : ℝ} (hl : 0 < l) (hQ : MemLp (fun ω => Q ω ^ 2) 2 ρ)
    (hB : (∫ ω, Q ω ^ 4 ∂ρ) ≤ B) : size ρ (fun ω => Q ω - Trim.clip l (Q ω)) ≤ √B / l := by
  have h := size_mono (ρ := ρ) (hQ.const_mul l⁻¹) fun ω => by
    simpa only [div_eq_inv_mul] using clip_le hl (Q ω)
  refine h.trans ?_
  rw [size_mul, abs_of_pos (inv_pos.mpr hl), ← div_eq_inv_mul, size]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) hl.le
  simpa only [← pow_mul] using hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble
end
