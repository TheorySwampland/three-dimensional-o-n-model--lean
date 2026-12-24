module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Ample
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Rigid

/-! Every centred polynomial of the lengths is a limit of radial drifts,
uniform-phase-diagram/arm/radial.md, lines 125–145. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
  {N : ℕ+} {a : Fin N} {n : ℕ} {R : ℝ}

omit [DecidableEq P] in
theorem flat_one_pos (hR : 0 < R) : 0 < flat n R (1 : C(P → ℝ, ℝ)) := by
  have h : flat n R (1 : C(P → ℝ, ℝ)) = (boxLaw P n R).real Set.univ := by
    rw [flat_apply]
    simp
  rw [h, boxLaw, Measure.real, Measure.pi_univ, ENNReal.toReal_prod]
  exact Finset.prod_pos fun p _ => lengthLaw_pos hR

namespace Frame

variable (M : Frame I E P)

/-- The drift as a linear map. -/
def rateL (a : Fin N) (R : ℝ) : MvPolynomial P ℝ →ₗ[ℝ] C(P → ℝ, ℝ) where
  toFun ψ := M.rate a (stream R ψ)
  map_add' φ ψ := by
    have h1 (p : P) : stream R (φ + ψ) p = stream R φ p + stream R ψ p := by
      rw [stream, map_add, mul_add]
      rfl
    ext t
    simp only [rate, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      supply, collect, gap, h1, map_add, map_sub, map_mul, map_sum, ContinuousMap.sum_apply,
      ContinuousMap.sub_apply, ContinuousMap.smul_apply, Finset.sum_add_distrib, smul_eq_mul]
    rw [← neg_add, ← add_div]
    congr 2
    simp only [add_mul, sub_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  map_smul' c ψ := by
    have h1 (p : P) : stream R (c • ψ) p = c • stream R ψ p := by
      rw [stream, Derivation.map_smul, mul_smul_comm]
      rfl
    ext t
    simp only [rate, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      supply, collect, gap, h1, map_smul, Derivation.map_smul, map_sub, map_mul, map_sum,
      ContinuousMap.sum_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← Finset.smul_sum]
    rw [mul_neg, ← mul_div_assoc]
    congr 2
    rw [mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring

/-- The weight of the lengths. -/
def heft (a : Fin N) : C(P → ℝ, ℝ) := M.moment a 1 * densityC

omit [DecidableEq I] [DecidableEq P] in
theorem heft_pos (a : Fin N) (t : P → ℝ) : 0 < M.heft a t :=
  mul_pos (M.moment_pos a t) (density_pos t)

variable {M}

/-- The drift represents the form. -/
theorem inner_rate (hN : 2 ≤ (N : ℕ)) (hR : 0 < R) (a : Fin N) (φ ψ : MvPolynomial P ℝ) :
    ⟪trace (N - 1) R φ, place (N - 1) R (M.rateL a R ψ * M.heft a)⟫_ℝ =
      form (N - 1) R (M.ample a) φ ψ := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [this]
  have h1 := gauss_rate (M := M) hN hR a ψ φ
  change ⟪place (N - 1) R (val φ), _⟫_ℝ = _
  rw [inner_place]
  have h2 : flat (N - 1) R (val φ * (M.rateL a R ψ * M.heft a)) =
      gauss (N - 1) R (val φ * (M.rate a (stream R ψ) * M.moment a 1)) := by
    rw [gauss_eq_flat]
    refine congrArg _ (ContinuousMap.ext fun t => ?_)
    simp only [heft, ContinuousMap.mul_apply]
    change _ * (M.rate a (stream R ψ) t * _) = _
    ring
  rw [h2, h1, form]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [gauss_eq_flat]
  refine congrArg _ (ContinuousMap.ext fun t => ?_)
  have h3 := M.length_mul_swing a p t
  have hx : val (X p : MvPolynomial P ℝ) t = t p ^ 2 / 2 := by rw [val_apply, eval_X]
  simp only [ample, mag, slab, stream, map_mul, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
    smul_eq_mul, arm_new, hx]
  have h4 : t p ^ 2 / 2 * (2 / ((N : ℝ) - 1) * M.moment a (M.swing a p) t) =
      t p * M.moment a (X (Sum.inr p, a)) t := by
    rw [show t p ^ 2 / 2 * (2 / ((N : ℝ) - 1) * M.moment a (M.swing a p) t) =
      t p * (t p * M.moment a (M.swing a p) t) / ((N : ℝ) - 1) by ring, h3]
    field_simp
  linear_combination (-(val (brim R p) t * val (pderiv p ψ) t * val (pderiv p φ) t *
    densityC t)) * h4

/-- Approximation of a centred polynomial by drifts. -/
theorem exists_rate (hM : M.Ferromagnetic) (hp : 0 < M.pull) (hN : 2 ≤ (N : ℕ)) (hR : 0 < R)
    (a : Fin N) {F : MvPolynomial P ℝ} (hF : gauss (N - 1) R (val F * M.moment a 1) = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ ψ : MvPolynomial P ℝ, gauss (N - 1) R
      ((val F - M.rate a (stream R ψ)) ^ 2 * M.moment a 1) ≤ ε := by
  let n := (N : ℕ) - 1
  let L : MvPolynomial P ℝ →ₗ[ℝ] Room P n R := (place n R).comp (M.rateL a R)
  obtain ⟨r, B, hB⟩ := exists_bands hM hp hN a R
  have hmem : trace n R F ∈ (LinearMap.range L).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    let q : C(P → ℝ, ℝ) := ⟨fun t => (M.heft a t)⁻¹,
      (M.heft a).continuous.inv₀ fun t => (M.heft_pos a t).ne'⟩
    have hq (G : C(P → ℝ, ℝ)) : q * (G * M.heft a) = G := ContinuousMap.ext fun t => by
      change (M.heft a t)⁻¹ * (G t * M.heft a t) = G t
      rw [mul_comm (G t), inv_mul_cancel_left₀ (M.heft_pos a t).ne']
    obtain ⟨y, hy⟩ := exists_factor u q
    have h0 (ψ : MvPolynomial P ℝ) : ⟪y, place n R (M.rateL a R ψ * M.heft a)⟫_ℝ = 0 := by
      rw [hy, hq, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hu _ ⟨ψ, rfl⟩
    have h1 := constant_of_orthogonal hR hB (w := fun ψ => place n R (M.rateL a R ψ * M.heft a))
      (fun φ ψ => inner_rate hN hR a φ ψ) h0
    have hf : 0 < flat n R (val (1 : MvPolynomial P ℝ)) := by
      rw [map_one]
      exact flat_one_pos hR
    let c := ⟪y, trace n R 1⟫_ℝ / flat n R (val (1 : MvPolynomial P ℝ))
    have h2 : y = c • trace n R (1 : MvPolynomial P ℝ) := by
      refine sub_eq_zero.mp (eq_zero_of_inner_val fun φ => ?_)
      change ⟪y - _, trace n R φ⟫_ℝ = 0
      rw [inner_sub_left, real_inner_smul_left, inner_trace, one_mul, sub_eq_zero,
        div_mul_eq_mul_div, eq_div_iff hf.ne']
      exact h1 φ
    change ⟪u, place n R (val F)⟫_ℝ = 0
    rw [← hq (val F), ← hy, h2, real_inner_smul_left]
    change c * ⟪place n R (val 1), _⟫_ℝ = 0
    rw [inner_place, map_one, one_mul]
    have h3 : flat n R (val F * M.heft a) = gauss n R (val F * M.moment a 1) := by
      rw [gauss_eq_flat, heft, mul_assoc]
    rw [h3, hF, mul_zero]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ t : P → ℝ, (∀ q, 0 ≤ t q) → (∀ q, t q ≤ R) → M.heft a t ≤ b := by
    have hK : IsCompact (Set.univ.pi fun _ : P => Set.Icc (0 : ℝ) R) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn (M.heft a).continuous.continuousOn
    exact ⟨b, fun t h0 h1 => (le_abs_self _).trans (hb t fun q _ => ⟨h0 q, h1 q⟩)⟩
  have hb1 : 0 < |b| + 1 := by positivity
  obtain ⟨z, ⟨ψ, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hmem (√(ε / (|b| + 1)))
    (Real.sqrt_pos.mpr (div_pos hε hb1))
  refine ⟨ψ, ?_⟩
  let G := val F - M.rate a (stream R ψ)
  have h1 : ‖place n R G‖ ^ 2 ≤ ε / (|b| + 1) := by
    rw [dist_eq_norm] at hz
    have h2 : trace n R F - L ψ = place n R G := (map_sub (place n R) _ _).symm
    rw [h2] at hz
    exact (pow_le_pow_left₀ (norm_nonneg _) hz.le 2).trans_eq
      (Real.sq_sqrt (div_pos hε hb1).le)
  rw [norm_place_sq, le_div_iff₀ hb1] at h1
  refine le_trans ?_ h1
  rw [gauss_eq_flat, mul_comm _ (|b| + 1)]
  refine le_trans ?_ (LinearMap.map_smul (flat n R) (|b| + 1) (G * G)).le
  refine flat_mono fun t h0 h1 => ?_
  have h2 : M.heft a t ≤ |b| + 1 := (hb t h0 h1).trans (by linarith only [le_abs_self b])
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (G t))
  change G t ^ 2 * M.moment a 1 t * density t ≤ (|b| + 1) * (G t * G t)
  change G t ^ 2 * (M.moment a 1 t * density t) ≤ _ at h3
  linarith only [h3]

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
