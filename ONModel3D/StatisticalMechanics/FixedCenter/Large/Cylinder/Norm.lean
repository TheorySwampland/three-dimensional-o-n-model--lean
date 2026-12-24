module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Operator
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Mean squares of the iterates of a Hermitian kernel. They are
log-convex and bounded by the Hilbert–Schmidt norm of a high power,
center-plane/tilt-cost.md, lines 49–60 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter
open scoped ComplexConjugate

variable {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
  {ρ : Measure X} [IsProbabilityMeasure ρ]


omit [SecondCountableTopology X] [T2Space X] in
theorem sq_integral_mul_le {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x * g x ∂ρ)^2 ≤ (∫ x, f x^2 ∂ρ) * ∫ x, g x^2 ∂ρ := by
  have hi {k : X → ℝ} (hk : Continuous k) : Integrable k ρ :=
    hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hq (t : ℝ) : 0 ≤ (∫ x, f x^2 ∂ρ) * (t * t) + (2 * ∫ x, f x * g x ∂ρ) * t +
      ∫ x, g x^2 ∂ρ := by
    have he : (∫ x, f x^2 ∂ρ) * (t * t) + (2 * ∫ x, f x * g x ∂ρ) * t + ∫ x, g x^2 ∂ρ =
        ∫ x, (f x * t + g x)^2 ∂ρ := by
      have h1 : (fun x => (f x * t + g x)^2) =
          fun x => (t * t * f x^2 + 2 * t * (f x * g x)) + g x^2 := by
        funext x
        ring
      have i1 : Integrable (fun x => t * t * f x^2) ρ := hi (by fun_prop)
      have i2 : Integrable (fun x => 2 * t * (f x * g x)) ρ := hi (by fun_prop)
      have i3 : Integrable (fun x => g x^2) ρ := hi (by fun_prop)
      have i4 : Integrable (fun x => t * t * f x^2 + 2 * t * (f x * g x)) ρ := i1.add i2
      rw [h1, integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [he]
    exact integral_nonneg fun _ => sq_nonneg _
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  linarith only [hd]

/-- The mean square of a function. -/
def mass (ρ : Measure X) (g : C(X, 𝕜)) : ℝ := ∫ x, ‖g x‖^2 ∂ρ

omit [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
  [IsProbabilityMeasure ρ] in
theorem mass_nonneg (g : C(X, 𝕜)) : 0 ≤ mass ρ g := integral_nonneg fun _ => sq_nonneg _

omit [SecondCountableTopology X] [T2Space X] in
theorem norm_pair_sq_le (f g : C(X, 𝕜)) :
    ‖∫ x, conj (f x) * g x ∂ρ‖^2 ≤ mass ρ f * mass ρ g := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x => ?_))) 2)
    (sq_integral_mul_le (ρ := ρ) f.continuous.norm g.continuous.norm)
  simp only [norm_mul, RCLike.norm_conj]

/-- The Hilbert–Schmidt norm squared. -/
def square (ρ : Measure X) (K : C(X × X, 𝕜)) : ℝ := ∫ x, ∫ y, ‖K (x, y)‖^2 ∂ρ ∂ρ

theorem mass_act_le (K : C(X × X, 𝕜)) (g : C(X, 𝕜)) :
    mass ρ (act ρ K g) ≤ square ρ K * mass ρ g := by
  have hr (x : X) : Continuous fun y => K (x, y) :=
    K.continuous.comp (continuous_const.prodMk continuous_id)
  have hu : Continuous (Function.uncurry fun x y => ‖K (x, y)‖^2) :=
    (continuous_pow 2).comp K.continuous.norm
  have hc : Continuous fun x => ∫ y, ‖K (x, y)‖^2 ∂ρ := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ρ) (f := fun x y => ‖K (x, y)‖^2)
        hu isCompact_univ
  unfold square mass
  rw [← integral_mul_const]
  refine integral_mono (((act ρ K g).continuous.norm.pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hc.mul continuous_const).integrable_of_hasCompactSupport
    (.of_compactSpace _)) fun x => ?_
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun y => ?_))) 2)
    (sq_integral_mul_le (ρ := ρ) (hr x).norm g.continuous.norm)
  exact norm_mul _ _

theorem Hermitian.pair_act {K : C(X × X, 𝕜)} (hK : Hermitian K) (f g : C(X, 𝕜)) :
    ∫ x, conj (f x) * act ρ K g x ∂ρ = ∫ x, conj (act ρ K f x) * g x ∂ρ := by
  have hc : Continuous fun p : X × X => conj (f p.1) * (K (p.1, p.2) * g p.2) :=
    (RCLike.continuous_conj.comp (f.continuous.comp continuous_fst)).mul
      (K.continuous.mul (g.continuous.comp continuous_snd))
  simp only [act_apply, ← integral_const_mul, ← integral_conj, ← integral_mul_const, map_mul]
  rw [integral_integral_swap (f := fun x y => conj (f x) * (K (x, y) * g y))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae
    (Eventually.of_forall fun x => ?_))
  dsimp only
  rw [hK x y, RCLike.conj_conj]
  ring

variable {K : C(X × X, 𝕜)}

theorem Hermitian.pair_iterate (hK : Hermitian K) (f g : C(X, 𝕜)) (n : ℕ) :
    ∫ x, conj (f x) * (act ρ K)^[n] g x ∂ρ = ∫ x, conj ((act ρ K)^[n] f x) * g x ∂ρ := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, hK.pair_act, ← Function.iterate_succ_apply' (act ρ K)]

theorem Hermitian.mass_convex (hK : Hermitian K) (g : C(X, 𝕜)) (n : ℕ) :
    mass ρ ((act ρ K)^[n + 1] g)^2 ≤
      mass ρ ((act ρ K)^[n] g) * mass ρ ((act ρ K)^[n + 2] g) := by
  let G (m : ℕ) := (act ρ K)^[m] g
  have he : ((mass ρ (G (n + 1)) : ℝ) : 𝕜) = ∫ x, conj (G n x) * G (n + 2) x ∂ρ := by
    have h1 : ((mass ρ (G (n + 1)) : ℝ) : 𝕜) = ∫ x, conj (G (n + 1) x) * G (n + 1) x ∂ρ := by
      rw [mass, ← integral_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only
        rw [RCLike.conj_mul]
        push_cast
        rfl)
    rw [h1]
    change ∫ x, conj ((act ρ K)^[n + 1] g x) * G (n + 1) x ∂ρ = ∫ x, conj (G n x) *
      (act ρ K)^[n + 1 + 1] g x ∂ρ
    rw [Function.iterate_succ_apply' (act ρ K) (n + 1) g, hK.pair_act,
      ← Function.iterate_succ_apply' (act ρ K) n g]
  have hs := norm_pair_sq_le (ρ := ρ) (G n) (G (n + 2))
  rw [← he, RCLike.norm_ofReal, sq_abs] at hs
  exact hs

/-- Interpolation of a log-convex sequence between its first and last terms. -/
theorem pow_le_of_convex {M : ℕ → ℝ} (h0 : ∀ n, 0 ≤ M n)
    (hM : ∀ n, M (n + 1)^2 ≤ M n * M (n + 2)) (n : ℕ) :
    ∀ k, k ≤ n → M k^n ≤ M 0^(n - k) * M n^k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl := Nat.le_zero.mp hk
    simp
  | succ n ih =>
    have hs : M n^(n + 1) ≤ M 0 * M (n + 1)^n := by
      rcases n with _ | n
      · simp
      · have h1 := ih n (Nat.le_succ n)
        rw [show n + 1 - n = 1 by omega, pow_one] at h1
        rcases (h0 (n + 1)).eq_or_lt with hz | hp
        · rw [← hz, zero_pow (by omega)]
          exact mul_nonneg (h0 0) (pow_nonneg (h0 _) _)
        refine le_of_mul_le_mul_right ?_ (pow_pos hp n)
        calc
          M (n + 1)^(n + 1 + 1) * M (n + 1)^n = (M (n + 1)^2)^(n + 1) := by ring
          _ ≤ (M n * M (n + 2))^(n + 1) := pow_le_pow_left₀ (sq_nonneg _) (hM n) _
          _ = M n^(n + 1) * M (n + 2)^(n + 1) := mul_pow _ _ _
          _ ≤ (M 0 * M (n + 1)^n) * M (n + 2)^(n + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (h0 _) _)
          _ = M 0 * M (n + 1 + 1)^(n + 1) * M (n + 1)^n := by ring
    intro k hk
    rcases hk.eq_or_lt with rfl | hk
    · simp
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl := Nat.le_zero.mp hk'
      simp
    refine le_of_pow_le_pow_left₀ (n := n) hn.ne'
      (mul_nonneg (pow_nonneg (h0 _) _) (pow_nonneg (h0 _) _)) ?_
    calc
      (M k^(n + 1))^n = (M k^n)^(n + 1) := by ring
      _ ≤ (M 0^(n - k) * M n^k)^(n + 1) := pow_le_pow_left₀ (pow_nonneg (h0 _) _) (ih k hk') _
      _ = (M 0^(n - k))^(n + 1) * (M n^(n + 1))^k := by ring
      _ ≤ (M 0^(n - k))^(n + 1) * (M 0 * M (n + 1)^n)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (h0 _) _) hs k)
          (pow_nonneg (pow_nonneg (h0 _) _) _)
      _ = M 0^((n - k) * (n + 1) + k) * (M (n + 1)^k)^n := by ring
      _ = (M 0^(n + 1 - k) * M (n + 1)^k)^n := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
        rw [show k + m - k = m by omega, show k + m + 1 - k = m + 1 by omega]
        ring

theorem Hermitian.mass_iterate_le (hK : Hermitian K) (g : C(X, 𝕜)) {k J : ℕ} (hk : k ≤ J + 1) :
    mass ρ ((act ρ K)^[k] g)^(J + 1) ≤ mass ρ g^(J + 1) * square ρ (power ρ K J)^k := by
  have h := pow_le_of_convex (M := fun n => mass ρ ((act ρ K)^[n] g)) (fun n => mass_nonneg _)
    (hK.mass_convex g) (J + 1) k hk
  have hJ : mass ρ ((act ρ K)^[J + 1] g) ≤ square ρ (power ρ K J) * mass ρ g := by
    rw [iterate_act]
    exact mass_act_le _ _
  refine h.trans ?_
  calc
    _ ≤ mass ρ g^(J + 1 - k) * (square ρ (power ρ K J) * mass ρ g)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg _) hJ k)
        (pow_nonneg (mass_nonneg _) _)
    _ = _ := by
      rw [mul_pow, mul_left_comm, ← pow_add, Nat.sub_add_cancel hk, mul_comm]

/-- A matrix element of an iterate in terms of a high Hilbert–Schmidt norm. -/
theorem Hermitian.pair_iterate_le (hK : Hermitian K) (f g : C(X, 𝕜)) {n J : ℕ} (hn : n ≤ J) :
    ‖∫ x, conj (f x) * (act ρ K)^[n] g x ∂ρ‖^(2 * (J + 1)) ≤
      (mass ρ f * mass ρ g)^(J + 1) * square ρ (power ρ K J)^n := by
  let a := n / 2
  let b := n - n / 2
  have hs : ∫ x, conj (f x) * (act ρ K)^[n] g x ∂ρ =
      ∫ x, conj ((act ρ K)^[a] f x) * (act ρ K)^[b] g x ∂ρ := by
    rw [← hK.pair_iterate, ← Function.iterate_add_apply, show a + b = n by unfold a b; omega]
  have h1 := hK.mass_iterate_le (ρ := ρ) f (k := a) (J := J) (by unfold a; omega)
  have h2 := hK.mass_iterate_le (ρ := ρ) g (k := b) (J := J) (by unfold b; omega)
  have h0 : 0 ≤ square ρ (power ρ K J) :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  rw [hs, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (norm_pair_sq_le _ _) _).trans ?_
  rw [mul_pow]
  refine (mul_le_mul h1 h2 (pow_nonneg (mass_nonneg _) _)
    (mul_nonneg (pow_nonneg (mass_nonneg _) _) (pow_nonneg h0 _))).trans_eq ?_
  rw [mul_mul_mul_comm, ← mul_pow, ← pow_add, show a + b = n by unfold a b; omega]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
