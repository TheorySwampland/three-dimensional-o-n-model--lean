module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Trace
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Chain

/-! An open chain of layers with one complex transfer kernel and a weight at each
layer. The weights enter by their largest value, and every step costs the
norm of the transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory
open FixedCenter.Large.Charge
open FixedCenter.Large.Cylinder (tail)
open scoped ComplexConjugate

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {K G : C(Y × Y, ℂ)} {b : C(Y, ℂ)} {ψ φ : ℕ → C(Y, ℂ)} {c : ℕ → ℝ} {r : ℝ}


/-- The chain after half of a common potential has been moved into the kernel. -/
def relay (μ : Measure Y) [IsProbabilityMeasure μ] (K : C(Y × Y, ℂ)) (ψ : ℕ → C(Y, ℂ))
    (b : C(Y, ℂ)) : ℕ → ℕ → C(Y, ℂ)
  | 0, l => ψ l * b
  | n + 1, l => ψ l * op μ K (relay μ K ψ b n (l + 1))

theorem tail_eq_relay (hK : ∀ x y, K (x, y) = b x * G (x, y) * b y)
    (hφ : ∀ l, φ l = b * (ψ l * b)) (n l : ℕ) :
    tail μ φ (fun _ => G) n l = b * relay μ K ψ b n l := by
  induction n generalizing l with
  | zero => exact hφ l
  | succ n ih =>
    ext x
    change φ l x * ∫ y, G (x, y) * tail μ φ (fun _ => G) n (l + 1) y ∂μ =
      b x * (ψ l x * ∫ y, K (x, y) * relay μ K ψ b n (l + 1) y ∂μ)
    rw [ih, hφ, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change b x * (ψ l x * b x) * (G (x, y) * (b y * relay μ K ψ b n (l + 1) y)) =
      b x * (ψ l x * (K (x, y) * relay μ K ψ b n (l + 1) y))
    rw [hK]
    ring

omit [T2Space Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem moment_zero_mul_le [OpensMeasurableSpace Y] (A : C(Y, ℂ) →L[ℂ] C(Y, ℂ)) {f g : C(Y, ℂ)} {C : ℝ}
    (hg : ∀ y, ‖g y‖ ≤ C) : moment μ A (g * f) 0 ≤ C ^ 2 * moment μ A f 0 := by
  rw [moment_zero, moment_zero, ← integral_const_mul]
  refine integral_mono (((g * f).continuous.norm.pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((f.continuous.norm.pow 2).const_mul _).integrable_of_hasCompactSupport
    (.of_compactSpace _)) fun y => ?_
  change ‖g y * f y‖ ^ 2 ≤ C ^ 2 * ‖f y‖ ^ 2
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hg y) 2) (sq_nonneg _)

theorem moment_zero_op_le (hP : Positive μ (op μ K)) (hr : Bounded μ (op μ K) r) (f : C(Y, ℂ)) :
    moment μ (op μ K) (op μ K f) 0 ≤ r ^ 2 * moment μ (op μ K) f 0 := by
  refine le_trans (le_of_eq ?_) (hP.moment_le hr f 2)
  change (dot μ (op μ K f) (op μ K f)).re = (dot μ f ((op μ K ^ 2) f)).re
  rw [← hP.symm, pow_two]
  rfl

theorem moment_relay_le (hP : Positive μ (op μ K)) (hr : Bounded μ (op μ K) r)
    (hψ : ∀ l y, ‖ψ l y‖ ≤ Real.exp (c l)) (n l : ℕ) :
    moment μ (op μ K) (relay μ K ψ b n l) 0 ≤
      (Real.exp (∑ k ∈ Finset.range (n + 1), c (l + k)) * r ^ n) ^ 2 * moment μ (op μ K) b 0 := by
  induction n generalizing l with
  | zero =>
    refine (moment_zero_mul_le (op μ K) (f := b) (hψ l)).trans_eq ?_
    simp
  | succ n ih =>
    refine (moment_zero_mul_le (op μ K) (f := op μ K (relay μ K ψ b n (l + 1))) (hψ l)).trans ?_
    refine (mul_le_mul_of_nonneg_left ((moment_zero_op_le hP hr _).trans
      (mul_le_mul_of_nonneg_left (ih (l + 1)) (sq_nonneg _))) (sq_nonneg _)).trans_eq ?_
    rw [Finset.sum_range_succ' _ (n + 1), add_zero, Real.exp_add]
    simp only [show ∀ k, l + 1 + k = l + (k + 1) from fun k => by omega]
    ring

/-- The bound of a chain of `n` steps. -/
theorem norm_chain_le (hK : ∀ x y, K (x, y) = b x * G (x, y) * b y)
    (hP : Positive μ (op μ K)) (hr : Bounded μ (op μ K) r)
    (hφ : ∀ l, φ l = b * (ψ l * b)) (hψ : ∀ l y, ‖ψ l y‖ ≤ Real.exp (c l)) (n : ℕ) :
    ‖∫ x, tail μ φ (fun _ => G) n 0 x ∂μ‖ ≤
      Real.exp (∑ k ∈ Finset.range (n + 1), c k) * r ^ n * ∫ y, ‖b y‖ ^ 2 ∂μ := by
  let u := relay μ K ψ b n 0
  let m := ∫ y, ‖b y‖ ^ 2 ∂μ
  let a := Real.exp (∑ k ∈ Finset.range (n + 1), c k) * r ^ n
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  have ha : 0 ≤ a := mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.1 n)
  have h1 : ∫ y, ‖u y‖ ^ 2 ∂μ ≤ a ^ 2 * m := by
    have h := moment_relay_le (b := b) hP hr hψ n 0
    simp only [moment_zero, zero_add] at h
    exact h
  have h2 : ‖∫ x, tail μ φ (fun _ => G) n 0 x ∂μ‖ ≤ ∫ y, ‖b y‖ * ‖u y‖ ∂μ := by
    rw [tail_eq_relay hK hφ]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
    exact norm_mul _ _
  have h3 := sq_integral_mul_le (μ := μ) b.continuous.norm u.continuous.norm
  refine h2.trans (le_of_sq_le_sq ?_ (mul_nonneg ha hm))
  calc
    _ ≤ m * ∫ y, ‖u y‖ ^ 2 ∂μ := h3
    _ ≤ m * (a ^ 2 * m) := mul_le_mul_of_nonneg_left h1 hm
    _ = (a * m) ^ 2 := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
