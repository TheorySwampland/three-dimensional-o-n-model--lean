module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The ratio of the matrix elements of a rotated and an unrotated
transfer, center-plane/tilt-cost.md, lines 49–60. The two end functions
enter through their integrals only and cancel -/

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

/-- The complex function with the same values. -/
def lift (f : C(X, ℝ)) : C(X, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

theorem mass_act_lift_le {L : C(X × X, ℂ)} {c₂ : ℝ} (hL : ∀ z, ‖L z‖ ≤ c₂)
    {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) : mass ρ (act ρ L (lift f)) ≤ (c₂ * ∫ x, f x ∂ρ)^2 := by
  have hx (x : X) : ‖act ρ L (lift f) x‖ ≤ c₂ * ∫ y, f y ∂ρ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_real (f.continuous.const_mul _))
      (Eventually.of_forall fun y => ?_)
    change ‖L (x, y) * (f y : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf y)]
    exact mul_le_mul_of_nonneg_right (hL _) (hf y)
  have h := integral_mono (μ := ρ) (integrable_real ((continuous_pow 2).comp
    (act ρ L (lift f)).continuous.norm)) (integrable_const ((c₂ * ∫ x, f x ∂ρ)^2))
    fun x => pow_le_pow_left₀ (norm_nonneg _) (hx x) 2
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h

theorem le_pair (hK : Hermitian K) (hc : 0 ≤ c₀) (h1 : ∀ z, c₀ ≤ K z) {f g : C(X, ℝ)}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (m : ℕ) :
    c₀^2 * ((∫ x, f x ∂ρ) * ∫ x, g x ∂ρ) * volume ρ K m ≤
      ∫ x, f x * (act ρ K)^[m + 2] g x ∂ρ := by
  have h0 (z : X × X) : 0 ≤ K z := hc.trans (h1 z)
  let F := ∫ x, f x ∂ρ
  let G := ∫ x, g x ∂ρ
  have hF : 0 ≤ F := integral_nonneg hf
  have hG : 0 ≤ G := integral_nonneg hg
  have hb (x : X) : c₀ * G * (act ρ K)^[m] 1 x ≤ (act ρ K)^[m] (act ρ K g) x := by
    have h := iterate_mono (ρ := ρ) h0 m (f := (c₀ * G) • (1 : C(X, ℝ))) (g := act ρ K g)
      (fun x => by simpa using le_act h1 hg x) x
    rw [iterate_smul] at h
    exact h
  have he : ∫ x, f x * (act ρ K)^[m + 2] g x ∂ρ =
      ∫ x, act ρ K f x * (act ρ K)^[m] (act ρ K g) x ∂ρ := by
    have h := pair_iterate_real (ρ := ρ) hK f ((act ρ K)^[m] (act ρ K g)) 1
    rw [Function.iterate_one] at h
    rw [← h, show m + 2 = 1 + m + 1 by omega, Function.iterate_succ_apply,
      Function.iterate_add_apply, Function.iterate_one]
  rw [he, volume, ← integral_const_mul]
  refine integral_mono (integrable_real (((act ρ K)^[m] 1).continuous.const_mul _))
    (integrable_real ((act ρ K f).continuous.mul ((act ρ K)^[m] (act ρ K g)).continuous))
    fun x => ?_
  have hu := iterate_nonneg (ρ := ρ) h0 m (f := 1) (fun _ => zero_le_one) x
  calc
    c₀^2 * (F * G) * (act ρ K)^[m] 1 x = (c₀ * F) * (c₀ * G * (act ρ K)^[m] 1 x) := by ring
    _ ≤ act ρ K f x * (act ρ K)^[m] (act ρ K g) x :=
      mul_le_mul (le_act h1 hf x) (hb x) (mul_nonneg (mul_nonneg hc hG) hu)
        (integral_nonneg fun y => mul_nonneg (h0 _) (hf y))

/-- The numerical step from high powers to one fixed length. -/
private theorem arithmetic {A B u Γ σ τ : ℝ} {m k J : ℕ} (hc : 0 < c₀) (hcc : c₀ ≤ c₁)
    (hk : 0 < k) (hJ : J + 1 = k * (m + 1)) (hB : 0 ≤ B) (hu : 0 ≤ u) (hΓ : 0 ≤ Γ)
    (hσ : c₀^(2 * (J + 1)) ≤ σ) (hσ' : c₀ * σ ≤ c₁^(2 * k + 1) * u^(2 * k))
    (hτ : τ ≤ Γ^(2 * (J + 1)) * σ) (hτ0 : 0 ≤ τ) (hA : A^(2 * (J + 1)) ≤ B^(2 * (J + 1)) * τ^m) :
    A ≤ B * Γ^m * ((c₁ / c₀)^2 * u) := by
  have hc1 : 0 < c₁ := hc.trans_le hcc
  have hσ0 : 0 < σ := (pow_pos hc _).trans_le hσ
  have hr : 1 ≤ c₁ / c₀ := (one_le_div hc).mpr hcc
  have hs : σ^m ≤ ((c₁ / c₀)^2 * u)^(2 * (J + 1)) := by
    refine le_of_mul_le_mul_right ?_ hσ0
    have h2 : σ ≤ (c₁ / c₀)^(2 * k + 1) * (c₀ * u)^(2 * k) := by
      refine le_of_mul_le_mul_left (hσ'.trans_eq ?_) hc
      have he : c₁ = c₁ / c₀ * c₀ := (div_mul_cancel₀ _ hc.ne').symm
      conv_lhs => rw [he]
      ring
    calc
      σ^m * σ = σ^(m + 1) := (pow_succ _ _).symm
      _ ≤ ((c₁ / c₀)^(2 * k + 1) * (c₀ * u)^(2 * k))^(m + 1) := pow_le_pow_left₀ hσ0.le h2 _
      _ = ((c₁ / c₀)^(2 * k + 1))^(m + 1) * u^(2 * (J + 1)) * c₀^(2 * (J + 1)) := by
        rw [hJ]
        ring
      _ ≤ ((c₁ / c₀)^(4 * k))^(m + 1) * u^(2 * (J + 1)) * σ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ hr (by omega)) _) (by positivity)) hσ (by positivity) (by positivity)
      _ = ((c₁ / c₀)^2 * u)^(2 * (J + 1)) * σ := by
        rw [hJ]
        ring
  refine le_of_pow_le_pow_left₀ (n := 2 * (J + 1)) (by omega) (by positivity) ?_
  calc
    A^(2 * (J + 1)) ≤ B^(2 * (J + 1)) * (Γ^(2 * (J + 1)) * σ)^m :=
      hA.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0 hτ _) (by positivity))
    _ = B^(2 * (J + 1)) * (Γ^m)^(2 * (J + 1)) * σ^m := by ring
    _ ≤ B^(2 * (J + 1)) * (Γ^m)^(2 * (J + 1)) * ((c₁ / c₀)^2 * u)^(2 * (J + 1)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (B * Γ^m * ((c₁ / c₀)^2 * u))^(2 * (J + 1)) := by ring

/-- One comparison of cyclic traces controls every pair of positive ends. -/
theorem pair_le (hK : Hermitian K) (hc : 0 < c₀) (h0 : ∀ z, c₀ ≤ K z) (h1 : ∀ z, K z ≤ c₁)
    {L : C(X × X, ℂ)} (hL : Hermitian L) {c₂ : ℝ} (h2 : ∀ z, ‖L z‖ ≤ c₂)
    {m k J : ℕ} (hk : 0 < k) (hJ : J + 1 = k * (m + 1)) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hs : square ρ (power ρ L J) ≤ Γ^(2 * (J + 1)) * square ρ (power ρ K J))
    {f g : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ‖∫ x, (f x : ℂ) * (act ρ L)^[m + 2] (lift g) x ∂ρ‖ ≤
      (c₂ / c₀)^2 * (c₁ / c₀)^2 * Γ^m * ∫ x, f x * (act ρ K)^[m + 2] g x ∂ρ := by
  have hn (z : X × X) : 0 ≤ K z := hc.le.trans (h0 z)
  have hcc : c₀ ≤ c₁ := by
    obtain ⟨x⟩ : Nonempty X := nonempty_of_isProbabilityMeasure ρ
    exact (h0 (x, x)).trans (h1 (x, x))
  let F := ∫ x, f x ∂ρ
  let G := ∫ x, g x ∂ρ
  have hF : 0 ≤ F := integral_nonneg hf
  have hG : 0 ≤ G := integral_nonneg hg
  let u := volume ρ K m
  have hu : 0 ≤ u := volume_nonneg hn m
  have he : ∫ x, (f x : ℂ) * (act ρ L)^[m + 2] (lift g) x ∂ρ =
      ∫ x, conj (act ρ L (lift f) x) * (act ρ L)^[m] (act ρ L (lift g)) x ∂ρ := by
    have h := hL.pair_act (ρ := ρ) (lift f) ((act ρ L)^[m] (act ρ L (lift g)))
    rw [← h, show m + 2 = 1 + m + 1 by omega, Function.iterate_succ_apply,
      Function.iterate_add_apply, Function.iterate_one]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (f x : ℂ) * _ = conj (f x : ℂ) * _
    rw [Complex.conj_ofReal]
  have hmJ : m ≤ J := by
    have : m + 1 ≤ k * (m + 1) := Nat.le_mul_of_pos_left _ hk
    omega
  have hA := hL.pair_iterate_le (ρ := ρ) (act ρ L (lift f)) (act ρ L (lift g)) hmJ
  rw [← he] at hA
  have hB : (mass ρ (act ρ L (lift f)) * mass ρ (act ρ L (lift g)))^(J + 1) ≤
      (c₂^2 * (F * G))^(2 * (J + 1)) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (mass_nonneg _) (mass_nonneg _)) ?_ _
    refine (mul_le_mul (mass_act_lift_le h2 hf) (mass_act_lift_le h2 hg)
      (mass_nonneg _) (sq_nonneg _)).trans_eq ?_
    unfold F G
    ring
  have hq0 : 0 ≤ square ρ (power ρ L J) :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hσ' : c₀ * square ρ (power ρ K J) ≤ c₁^(2 * k + 1) * u^(2 * k) := by
    have h3 := square_power_le (ρ := ρ) hK hn h1 J
    have h4 := le_volume_succ (ρ := ρ) hn h0 (2 * J)
    have h5 := volume_mul_le (ρ := ρ) hK hn h1 (hc.le.trans hcc) m (2 * k - 1)
    have h6 : (2 * k - 1) * (m + 1) + m = 2 * J + 1 := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
      simp only [zero_add] at hJ ⊢
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      have : 2 * (J + 1) = 2 * ((n + 1) * (m + 1)) := by rw [hJ]
      ring_nf at this ⊢
      omega
    rw [h6, show 2 * k - 1 + 1 = 2 * k by omega] at h5
    calc
      c₀ * square ρ (power ρ K J) ≤ c₀ * (c₁^2 * volume ρ K (2 * J)) :=
        mul_le_mul_of_nonneg_left h3 hc.le
      _ = c₁^2 * (c₀ * volume ρ K (2 * J)) := by ring
      _ ≤ c₁^2 * (c₁^(2 * k - 1) * u^(2 * k)) :=
        mul_le_mul_of_nonneg_left (h4.trans h5) (sq_nonneg _)
      _ = _ := by rw [← mul_assoc, ← pow_add, show 2 + (2 * k - 1) = 2 * k + 1 by omega]
  have h7 := arithmetic (A := ‖∫ x, (f x : ℂ) * (act ρ L)^[m + 2] (lift g) x ∂ρ‖)
    (B := c₂^2 * (F * G)) (u := u) hc hcc hk hJ (by positivity) hu hΓ
    (le_square_power hn hc.le h0 J) hσ' hs hq0
    (hA.trans (mul_le_mul_of_nonneg_right hB (pow_nonneg hq0 _)))
  refine h7.trans ?_
  have h8 := le_pair (ρ := ρ) hK hc.le h0 hf hg m
  calc
    c₂^2 * (F * G) * Γ^m * ((c₁ / c₀)^2 * u) =
        (c₂ / c₀)^2 * (c₁ / c₀)^2 * Γ^m * (c₀^2 * (F * G) * u) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
