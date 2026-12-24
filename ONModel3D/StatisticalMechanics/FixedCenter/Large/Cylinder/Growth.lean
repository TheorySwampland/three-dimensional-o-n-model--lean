module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The matrix elements of a rotated transfer between two arbitrary
positive end functions, center-plane/tilt-cost.md, lines 49–60. The bound
uses cyclic traces of one large length and does not depend on the ends -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter
open scoped ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
  {ρ : Measure X} [IsProbabilityMeasure ρ] {K : C(X × X, ℝ)} {c₀ c₁ : ℝ}


omit [SecondCountableTopology X] [T2Space X] in
private theorem integrable_real {f : X → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [T2Space X] in
private theorem continuous_link (K : C(X × X, ℝ)) (x : X) : Continuous fun y => K (x, y) :=
  K.continuous.comp (continuous_const.prodMk continuous_id)

theorem act_mono (h0 : ∀ z, 0 ≤ K z) {f g : C(X, ℝ)} (h : ∀ x, f x ≤ g x) (x : X) :
    act ρ K f x ≤ act ρ K g x :=
  integral_mono (integrable_real ((continuous_link K x).mul f.continuous))
    (integrable_real ((continuous_link K x).mul g.continuous))
    fun y => mul_le_mul_of_nonneg_left (h y) (h0 _)

theorem iterate_mono (h0 : ∀ z, 0 ≤ K z) (n : ℕ) {f g : C(X, ℝ)} (h : ∀ x, f x ≤ g x) (x : X) :
    (act ρ K)^[n] f x ≤ (act ρ K)^[n] g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact act_mono h0 ih x

theorem act_smul (K : C(X × X, ℝ)) (c : ℝ) (f : C(X, ℝ)) : act ρ K (c • f) = c • act ρ K f := by
  ext x
  simp only [act_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

theorem iterate_smul (K : C(X × X, ℝ)) (n : ℕ) (c : ℝ) (f : C(X, ℝ)) :
    (act ρ K)^[n] (c • f) = c • (act ρ K)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, act_smul, Function.iterate_succ_apply']

theorem act_le (h1 : ∀ z, K z ≤ c₁) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) (x : X) :
    act ρ K f x ≤ c₁ * ∫ y, f y ∂ρ := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_real ((continuous_link K x).mul f.continuous))
    (integrable_real (f.continuous.const_mul _))
    fun y => mul_le_mul_of_nonneg_right (h1 _) (hf y)

theorem le_act (h1 : ∀ z, c₀ ≤ K z) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) (x : X) :
    c₀ * ∫ y, f y ∂ρ ≤ act ρ K f x := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_real (f.continuous.const_mul _))
    (integrable_real ((continuous_link K x).mul f.continuous))
    fun y => mul_le_mul_of_nonneg_right (h1 _) (hf y)

/-- The integral of an iterate on the constant function. -/
def volume (ρ : Measure X) [IsProbabilityMeasure ρ] (K : C(X × X, ℝ)) (n : ℕ) : ℝ :=
  ∫ x, (act ρ K)^[n] 1 x ∂ρ

theorem iterate_nonneg (h0 : ∀ z, 0 ≤ K z) (n : ℕ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ (act ρ K)^[n] f x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact integral_nonneg fun y => mul_nonneg (h0 _) (ih y)

theorem volume_nonneg (h0 : ∀ z, 0 ≤ K z) (n : ℕ) : 0 ≤ volume ρ K n :=
  integral_nonneg fun x => iterate_nonneg h0 n (fun _ => zero_le_one) x

theorem pair_iterate_real (hK : Hermitian K) (f g : C(X, ℝ)) (n : ℕ) :
    ∫ x, f x * (act ρ K)^[n] g x ∂ρ = ∫ x, (act ρ K)^[n] f x * g x ∂ρ := by
  simpa only [conj_trivial] using hK.pair_iterate (ρ := ρ) f g n

theorem volume_add_le (hK : Hermitian K) (h0 : ∀ z, 0 ≤ K z) (h1 : ∀ z, K z ≤ c₁) (a b : ℕ) :
    volume ρ K (a + b + 1) ≤ c₁ * (volume ρ K a * volume ρ K b) := by
  have he : volume ρ K (a + b + 1) =
      ∫ x, (act ρ K)^[a] 1 x * act ρ K ((act ρ K)^[b] 1) x ∂ρ := by
    have h := pair_iterate_real (ρ := ρ) hK 1 (act ρ K ((act ρ K)^[b] 1)) a
    simp only [ContinuousMap.one_apply, one_mul] at h
    rw [← h, volume, show a + b + 1 = a + (b + 1) by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply']
  have hb := iterate_nonneg (ρ := ρ) h0 b (f := 1) fun _ => zero_le_one
  have ha := iterate_nonneg (ρ := ρ) h0 a (f := 1) fun _ => zero_le_one
  rw [he, mul_left_comm, volume, ← integral_mul_const]
  refine integral_mono (integrable_real (((act ρ K)^[a] 1).continuous.mul
    (act ρ K ((act ρ K)^[b] 1)).continuous)) (integrable_real
      (((act ρ K)^[a] 1).continuous.mul continuous_const)) fun x => ?_
  exact mul_le_mul_of_nonneg_left (act_le h1 hb x) (ha x)

theorem le_volume_succ (h0 : ∀ z, 0 ≤ K z) (h1 : ∀ z, c₀ ≤ K z) (n : ℕ) :
    c₀ * volume ρ K n ≤ volume ρ K (n + 1) := by
  have hb := iterate_nonneg (ρ := ρ) h0 n (f := 1) fun _ => zero_le_one
  have h := integral_mono (μ := ρ) (f := fun _ => c₀ * volume ρ K n)
    (g := fun x => act ρ K ((act ρ K)^[n] 1) x) (integrable_const _)
    (integrable_real (act ρ K ((act ρ K)^[n] 1)).continuous) fun x => le_act h1 hb x
  simpa only [integral_const, probReal_univ, one_smul, volume, Function.iterate_succ_apply']
    using h

theorem volume_mul_le (hK : Hermitian K) (h0 : ∀ z, 0 ≤ K z) (h1 : ∀ z, K z ≤ c₁)
    (hc : 0 ≤ c₁) (m k : ℕ) :
    volume ρ K (k * (m + 1) + m) ≤ c₁^k * volume ρ K m^(k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * (m + 1) + m = m + (k * (m + 1) + m) + 1 by ring]
    refine (volume_add_le hK h0 h1 _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (volume_nonneg h0 _)) hc).trans_eq ?_
    ring

theorem power_nonneg (h0 : ∀ z, 0 ≤ K z) (J : ℕ) (z : X × X) : 0 ≤ power ρ K J z := by
  induction J generalizing z with
  | zero => exact h0 z
  | succ J ih => exact integral_nonneg fun y => mul_nonneg (h0 _) (ih _)

theorem power_le (hK : Hermitian K) (h0 : ∀ z, 0 ≤ K z) (h1 : ∀ z, K z ≤ c₁) (J : ℕ) (x y : X) :
    power ρ K J (x, y) ≤ c₁ * (act ρ K)^[J] 1 y := by
  induction J generalizing y with
  | zero =>
    change K (x, y) ≤ c₁ * 1
    rw [mul_one]
    exact h1 _
  | succ J ih =>
    have he : power ρ K (J + 1) = comp ρ (power ρ K J) K :=
      (comp_power ρ K J 0).symm.trans rfl
    rw [he, comp_apply, Function.iterate_succ_apply', act_apply, ← integral_const_mul]
    refine integral_mono (integrable_real ((continuous_link _ x).mul
      (K.continuous.comp (continuous_id.prodMk continuous_const)))) (integrable_real
      (((continuous_link K y).mul ((act ρ K)^[J] 1).continuous).const_mul _)) fun z => ?_
    dsimp only
    rw [hK y z, conj_trivial, ← mul_assoc, mul_comm c₁, mul_assoc, mul_comm (power ρ K J (x, z))]
    exact mul_le_mul_of_nonneg_left (ih z) (h0 _)

theorem square_power_le (hK : Hermitian K) (h0 : ∀ z, 0 ≤ K z) (h1 : ∀ z, K z ≤ c₁) (J : ℕ) :
    square ρ (power ρ K J) ≤ c₁^2 * volume ρ K (2 * J) := by
  have he : volume ρ K (2 * J) = ∫ y, ((act ρ K)^[J] 1 y)^2 ∂ρ := by
    have h := pair_iterate_real (ρ := ρ) hK 1 ((act ρ K)^[J] 1) J
    simp only [ContinuousMap.one_apply, one_mul, ← sq] at h
    rw [volume, two_mul, Function.iterate_add_apply, h]
  have hx (x : X) : ∫ y, ‖power ρ K J (x, y)‖^2 ∂ρ ≤ c₁^2 * volume ρ K (2 * J) := by
    rw [he, ← integral_const_mul]
    refine integral_mono (integrable_real (((continuous_link _ x).norm).pow 2))
      (integrable_real ((((act ρ K)^[J] 1).continuous.pow 2).const_mul _)) fun y => ?_
    dsimp only
    rw [← mul_pow, Real.norm_of_nonneg (power_nonneg h0 J _)]
    exact pow_le_pow_left₀ (power_nonneg h0 J _) (power_le hK h0 h1 J x y) 2
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => integral_nonneg fun y =>
    sq_nonneg _) (integrable_const (c₁^2 * volume ρ K (2 * J))) (Eventually.of_forall hx)).trans_eq ?_
  simp

theorem le_power (h0 : ∀ z, 0 ≤ K z) (hc : 0 ≤ c₀) (h1 : ∀ z, c₀ ≤ K z) (J : ℕ) (z : X × X) :
    c₀^(J + 1) ≤ power ρ K J z := by
  induction J generalizing z with
  | zero =>
    rw [zero_add, pow_one]
    exact h1 z
  | succ J ih =>
    have h := integral_mono (μ := ρ) (f := fun _ => c₀^(J + 1 + 1))
      (g := fun y => K (z.1, y) * power ρ K J (y, z.2)) (integrable_const _)
      (integrable_real ((continuous_link K z.1).mul
        ((power ρ K J).continuous.comp (continuous_id.prodMk continuous_const)))) fun y => by
      rw [pow_succ']
      exact mul_le_mul (h1 _) (ih _) (pow_nonneg hc _) (h0 _)
    simp only [integral_const, probReal_univ, one_smul] at h
    exact h

theorem le_square_power (h0 : ∀ z, 0 ≤ K z) (hc : 0 ≤ c₀) (h1 : ∀ z, c₀ ≤ K z) (J : ℕ) :
    c₀^(2 * (J + 1)) ≤ square ρ (power ρ K J) := by
  have hu : Continuous (Function.uncurry fun x y => ‖power ρ K J (x, y)‖^2) :=
    (continuous_pow 2).comp (power ρ K J).continuous.norm
  have hx (x : X) : c₀^(2 * (J + 1)) ≤ ∫ y, ‖power ρ K J (x, y)‖^2 ∂ρ := by
    have h := integral_mono (μ := ρ) (f := fun _ => c₀^(2 * (J + 1)))
      (g := fun y => ‖power ρ K J (x, y)‖^2) (integrable_const _)
      (integrable_real (hu.comp (continuous_const.prodMk continuous_id))) fun y => by
      dsimp only
      rw [Real.norm_of_nonneg (power_nonneg h0 J _), mul_comm 2, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hc _) (le_power h0 hc h1 J _) 2
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hi : Continuous fun x => ∫ y, ‖power ρ K J (x, y)‖^2 ∂ρ := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ρ)
        (f := fun x y => ‖power ρ K J (x, y)‖^2) hu isCompact_univ
  have h := integral_mono (μ := ρ) (integrable_const _) (integrable_real hi) hx
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
