module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Modular
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Partition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A first order response is its radial derivative times the mean of the
profile. A profile and its rotation by half a period are replaced by their
maximum and minimum, which halves the period and keeps the modulus of
continuity. After finitely many steps every profile is almost constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
namespace Slope

open MeasureTheory Real

variable {A : C(Circle, ℝ) → ℝ} {a δ ε : ℝ} {f g : C(Circle, ℝ)}
    (μ : Measure Circle) [IsProbabilityMeasure μ]

private noncomputable def root (m : ℕ) : Circle := Circle.exp (2*π/(2^m : ℕ))

private theorem root_sq (m : ℕ) : root (m+1) * root (m+1) = root m := by
  rw [root, root, ← Circle.exp_add]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp
  ring

private def Steady (f : C(Circle, ℝ)) (δ ε : ℝ) : Prop :=
  ∀ z w, dist z w ≤ δ → |f z - f w| ≤ ε

private theorem Steady.turned (h : Steady f δ ε) (c : Circle) : Steady (turned c f) δ ε :=
  fun z w hz => h _ _ (by
    change dist ((c*z : Circle):ℂ) (c*w : Circle) ≤ δ
    rw [Circle.coe_mul, Circle.coe_mul, Complex.dist_eq, ← mul_sub, norm_mul, Circle.norm_coe,
      one_mul, ← Complex.dist_eq]
    exact hz)

private theorem Steady.sup (hf : Steady f δ ε) (hg : Steady g δ ε) : Steady (f ⊔ g) δ ε :=
  fun z w hz => (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hf z w hz) (hg z w hz))

private theorem Steady.inf (hf : Steady f δ ε) (hg : Steady g δ ε) : Steady (f ⊓ g) δ ε :=
  fun z w hz => (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hf z w hz) (hg z w hz))

private theorem integrable (f : C(Circle, ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integral_modular (f g : C(Circle, ℝ)) :
    (∫ z, f z ∂μ) + ∫ z, g z ∂μ = (∫ z, (f ⊔ g) z ∂μ) + ∫ z, (f ⊓ g) z ∂μ := by
  rw [← integral_add (integrable μ f) (integrable μ g),
    ← integral_add (integrable μ _) (integrable μ _)]
  exact integral_congr_ae (.of_forall fun z => (max_add_min (f z) (g z)).symm)

/-- An almost constant profile. -/
private theorem flat (h : Slope A a) (hf : ∀ z, |f z - f 1| ≤ ε) :
    |A f - a * ∫ z, f z ∂μ| ≤ 2*(a*ε) := by
  have hc : A (ContinuousMap.const _ (f 1)) = f 1 * a := by
    have hs := h.shift 0 (f 1)
    rwa [zero_add, h.zero, zero_add] at hs
  have h₁ := h.close (f := f) (g := ContinuousMap.const _ (f 1)) (ε := ε) fun z => by
    rw [ContinuousMap.const_apply]
    linarith only [(abs_le.mp (hf z)).2]
  have h₂ := h.close (f := ContinuousMap.const _ (f 1)) (g := f) (ε := ε) fun z => by
    rw [ContinuousMap.const_apply]
    linarith only [(abs_le.mp (hf z)).1]
  have hi : |(∫ z, f z ∂μ) - f 1| ≤ ε := by
    have hn := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => f z - f 1) (C := ε)
      (.of_forall hf)
    rw [integral_sub (integrable μ f) (integrable_const _), integral_const, probReal_univ,
      one_smul, mul_one] at hn
    exact hn
  rw [hc] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left hi h.nonneg
  rw [← abs_of_nonneg h.nonneg, ← abs_mul, abs_of_nonneg h.nonneg] at h₃
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₃
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₄,h₅]

private theorem periodic (h : Slope A a) {m : ℕ} (hm : 2*π/(2^m : ℕ) ≤ δ)
    (ht : turned (root m) f = f) (hf : Steady f δ ε) : |A f - a * ∫ z, f z ∂μ| ≤ 2*(a*ε) := by
  refine h.flat μ fun z => ?_
  obtain ⟨k,_,hk⟩ := exists_near (Nat.two_pow_pos m) z
  have hp (k : ℕ) : f (root m ^ k) = f 1 := by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih =>
      rw [pow_succ', ← ih]
      exact congrArg (fun u : C(Circle, ℝ) => u (root m ^ k)) ht
  rw [← hp k]
  exact hf _ _ (hk.trans hm)

private theorem halve [μ.IsMulLeftInvariant] (h : Slope A a) {M : ℕ} (hM : 2*π/(2^M : ℕ) ≤ δ)
    (j : ℕ) : ∀ m, m + j = M → ∀ f, turned (root m) f = f → Steady f δ ε →
      |A f - a * ∫ z, f z ∂μ| ≤ 2*(a*ε) := by
  induction j with
  | zero =>
    intro m hm f ht hf
    rw [add_zero] at hm
    exact h.periodic μ (hm ▸ hM) ht hf
  | succ j ih =>
    intro m hm f ht hf
    let g := turned (root (m+1)) f
    have hg : turned (root (m+1)) g = f := by
      refine Eq.trans (ContinuousMap.ext fun z => ?_) ht
      change f (root (m+1) * (root (m+1) * z)) = f (root m * z)
      rw [← mul_assoc, root_sq]
    have h₁ := ih (m+1) (by omega) (f ⊔ g) (by
      change g ⊔ turned (root (m+1)) g = f ⊔ g
      rw [hg, sup_comm]) (hf.sup (hf.turned _))
    have h₂ := ih (m+1) (by omega) (f ⊓ g) (by
      change g ⊓ turned (root (m+1)) g = f ⊓ g
      rw [hg, inf_comm]) (hf.inf (hf.turned _))
    have h₃ := h.modular f g
    have h₄ := integral_modular μ f g
    have h₅ : A g = A f := h.turn _ _
    have h₆ : ∫ z, g z ∂μ = ∫ z, f z ∂μ := integral_mul_left_eq_self (fun z => f z) _
    rw [h₅] at h₃
    rw [h₆] at h₄
    have h₇ : A f - a * ∫ z, f z ∂μ = ((A (f ⊔ g) - a * ∫ z, (f ⊔ g) z ∂μ) +
        (A (f ⊓ g) - a * ∫ z, (f ⊓ g) z ∂μ))/2 := by
      linear_combination h₃/2 - a*h₄/2
    obtain ⟨h₈,h₉⟩ := abs_le.mp h₁
    obtain ⟨h₁₀,h₁₁⟩ := abs_le.mp h₂
    rw [h₇, abs_le]
    constructor <;> linarith only [h₈,h₉,h₁₀,h₁₁]

/-- The response is the radial derivative times the mean of the profile. -/
theorem mean [μ.IsMulLeftInvariant] (h : Slope A a) (f : C(Circle, ℝ)) :
    A f = a * ∫ z, f z ∂μ := by
  have ha := h.nonneg
  refine eq_of_forall_dist_le fun ε hε => ?_
  let e := ε/(2*(a+1))
  have he : 0 < e := by positivity
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) e he
  obtain ⟨M,hM⟩ := exists_nat_gt (2*π/(δ/2))
  have hpow : 2*π/(2^M : ℕ) ≤ δ/2 := by
    have h₁ : (M:ℝ) < (2^M : ℕ) := Nat.cast_lt.mpr Nat.lt_two_pow_self
    have h₂ := hM.trans h₁
    rw [div_lt_iff₀ (half_pos hδ)] at h₂
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos M))]
    linarith only [h₂]
  have hz := h.halve μ hpow M 0 (zero_add M) f (ContinuousMap.ext fun z => by
      change f (root 0 * z) = f z
      rw [root, pow_zero, Nat.cast_one, div_one, Circle.exp_two_pi, one_mul]) fun z w hd => by
    rw [← Real.dist_eq]
    exact (hu (hd.trans_lt (half_lt_self hδ))).le
  rw [Real.dist_eq]
  refine hz.trans ?_
  have h₃ : 2*(a*e) = ε*(a/(a+1)) := by
    dsimp only [e]
    field_simp
  rw [h₃]
  exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith only))

end Slope
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
