module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Growth
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Hardy

/-! The pairing at one new site is controlled by the partition function and the
square terms, uniform-phase-diagram/arm/radial.md, lines 132–142. The factor is
the power minus two thirds of the field on the new site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
  {N : ℕ+} {a b : Fin N} {R : ℝ} {d : ℕ} {k K : ℝ}

theorem density_update (t : P → ℝ) (p : P) (r : ℝ) : density (Function.update t p r) =
    density (Function.update t p 0) * Real.exp (-(r ^ 2 / 2)) := by
  have hs (r : ℝ) : ∑ q, Function.update t p r q ^ 2 / 2 =
      r ^ 2 / 2 + ∑ q ∈ Finset.univ.erase p, t q ^ 2 / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun q hq => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)])
  rw [density, density, ← Real.exp_add, hs, hs 0]
  congr 1
  ring

namespace Frame

variable {M : Frame I E P}

omit [DecidableEq I] in
/-- The square of the first moment of the force at length zero. -/
theorem push_sq_le (hM : M.Admissible d k K) (hp : 0 < M.pull) (hab : a ≠ b) {t : P → ℝ}
    (ht : ∀ p, 0 ≤ t p) (p : P) : M.push a p t ^ 2 ≤
      3 * K * M.pull ^ (-(2 / 3) : ℝ) *
        (M.twist a b p t * M.moment a 1 (Function.update t p 0)) := by
  obtain ⟨h1, h2⟩ := push_pow_four_le hM hab ht p
  let x := M.push a p t
  let y := M.twist a b p t
  let z := M.moment a 1 (Function.update t p 0)
  have hz : 0 < z := M.moment_pos a _
  have hx : 0 < x := by
    have h0 := update_nonneg ht p (le_refl (0 : ℝ))
    refine lt_of_lt_of_le (mul_pos hp hz) ?_
    change _ ≤ M.push a p t
    rw [push_eq]
    exact le_add_of_nonneg_left (mul_nonneg (hM.strength p) (add_nonneg
      (axis_nonneg hM.toFerromagnetic a h0 _) (axis_nonneg hM.toFerromagnetic a h0 _)))
  have hy : 0 < y := lt_of_lt_of_le (mul_pos hp hx) h1
  have hK := hM.one_le
  let q := M.pull ^ (-(2 / 3) : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos hp _
  have hq3 : q ^ 3 * M.pull ^ 2 = 1 := by
    rw [← Real.rpow_natCast q 3, ← Real.rpow_mul hp.le, ← Real.rpow_natCast M.pull 2,
      ← Real.rpow_add hp]
    norm_num
  have h3 : (M.pull * x) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (mul_pos hp hx).le h1 2
  have h4 : (x ^ 2) ^ 3 ≤ (3 * K * q * (y * z)) ^ 3 := by
    calc (x ^ 2) ^ 3 = q ^ 3 * M.pull ^ 2 * (x ^ 4 * x ^ 2) := by rw [hq3]; ring
      _ = q ^ 3 * (x ^ 4 * (M.pull * x) ^ 2) := by ring
      _ ≤ q ^ 3 * (27 * K ^ 2 * (y * z ^ 3) * y ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (sq_nonneg _) (by positivity)) (by positivity)
      _ = K ^ 2 * (27 * (q ^ 3 * (y * z) ^ 3)) := by ring
      _ ≤ K ^ 3 * (27 * (q ^ 3 * (y * z) ^ 3)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) (by positivity)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) three_ne_zero).mp h4

/-- The estimate for all values of the other lengths. -/
theorem exists_site_bound (N : ℕ+) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (I E P : Type) [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
      (M : Frame I E P) (d : ℕ) (k : ℝ), M.Admissible d k K → 0 < M.pull →
      ∀ (a b : Fin N), a ≠ b → ∀ R : ℝ, 2 ≤ R → ∀ (p : P) (φ : MvPolynomial P ℝ) (c θ : ℝ),
        |c| ≤ 1 → 0 < θ →
        gauss (N - 1) R (c • (val φ * M.mag a (Sum.inr p))) ≤
          gauss (N - 1) R ((θ * (C * M.pull ^ (-(2 / 3) : ℝ))) • M.moment a 1 +
            θ⁻¹ • ((val (pderiv p φ) ^ 2 + bump p * val φ ^ 2) *
              M.dif a b (Sum.inr p) (Sum.inr p))) := by
  let n := (N : ℕ) - 1
  obtain ⟨A, hA, hh⟩ := exists_hardy n (5 * K)
  let g := ∫ r in (0 : ℝ)..2, r ^ n * Real.exp (-(r ^ 2 / 2))
  have hg : 0 < g := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr => ?_) two_pos
    have := hr.1
    positivity
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr N.pos
  let L : ℝ := N * (N + 2)
  have hL : 0 < L := by positivity
  let K' := max K 1
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  refine ⟨A ^ 2 * L * (3 * K') / g, by positivity, ?_⟩
  intro I E P _ _ _ _ _ M d k hM hp a b hab R hR p φ c θ hc hθ
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hKK : K' = K := max_eq_left hM.one_le
  refine gauss_le_of_slice (by linarith only [hR]) p fun t ht _ => ?_
  let u (r : ℝ) := Function.update t p r
  have hu : Continuous u := continuous_const.update p continuous_id
  let W (r : ℝ) := val φ (u r)
  let V (r : ℝ) := val (pderiv p φ) (u r)
  have hW : Continuous W := (val φ).continuous.comp hu
  have hV : Continuous V := (val (pderiv p φ)).continuous.comp hu
  have hd (r : ℝ) : HasDerivAt W (r * V r) r := hasDerivAt_val φ t p r
  let D := density (u 0)
  have hD : 0 < D := density_pos _
  let x := M.push a p t
  let y := M.twist a b p t
  let z := M.moment a 1 (u 0)
  have hz : 0 < z := M.moment_pos a _
  have hu0 := update_nonneg ht p (le_refl (0 : ℝ))
  have hx : 0 < x := by
    refine lt_of_lt_of_le (mul_pos hp hz) ?_
    change _ ≤ M.push a p t
    rw [push_eq]
    exact le_add_of_nonneg_left (mul_nonneg (hM.strength p) (add_nonneg
      (axis_nonneg hM.toFerromagnetic a hu0 _) (axis_nonneg hM.toFerromagnetic a hu0 _)))
  have hy : 0 < y := lt_of_lt_of_le (mul_pos hp hx) (push_pow_four_le hM hab ht p).1
  let T := cost n R W V
  have hT : 0 ≤ T := cost_nonneg hR0
  let F1 (r : ℝ) := M.moment a 1 (u r) * density (u r)
  let F2 (r : ℝ) := (V r ^ 2 + hat r * W r ^ 2) * M.dif a b (Sum.inr p) (Sum.inr p) (u r) *
    density (u r)
  have hden : Continuous fun r => density (u r) := continuous_density.comp hu
  have hF1 : Continuous F1 := ((M.moment a 1).continuous.comp hu).mul hden
  have hF2 : Continuous F2 := (((hV.pow 2).add (continuous_hat.mul (hW.pow 2))).mul
    ((M.dif a b (Sum.inr p) (Sum.inr p)).continuous.comp hu)).mul hden
  have s1 : ∫ r in (0 : ℝ)..R, r ^ n * ((c • (val φ * M.mag a (Sum.inr p))) (u r) *
      density (u r)) ≤ D * x * ∫ r in (0 : ℝ)..R, r ^ (n + 2) *
        Real.exp (5 * K * r - r ^ 2 / 2) * |W r| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hR0 (((continuous_id.pow n).mul
      (((c • (val φ * M.mag a (Sum.inr p))).continuous.comp hu).mul hden)).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => ?_
    have e1 := moment_axis_le hM a ht p hr.1
    have ur : arm (Sum.inr p : I ⊕ P) (u r) = r := Function.update_self _ _ _
    have e2 : 0 ≤ M.mag a (Sum.inr p) (u r) :=
      mul_nonneg (hr.1.trans_eq ur.symm)
        (axis_nonneg hM.toFerromagnetic a (update_nonneg ht p hr.1) _)
    have e3 : M.mag a (Sum.inr p) (u r) ≤ r * (r * Real.exp (5 * K * r) * x) := by
      rw [mag, ContinuousMap.mul_apply, ur]
      exact mul_le_mul_of_nonneg_left e1 hr.1
    have e4 : c * (W r * M.mag a (Sum.inr p) (u r)) ≤
        |W r| * (r * (r * Real.exp (5 * K * r) * x)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg e2]
      exact (mul_le_of_le_one_left (by positivity) hc).trans
        (mul_le_mul_of_nonneg_left e3 (abs_nonneg _))
    have e5 : density (u r) = D * Real.exp (-(r ^ 2 / 2)) := density_update t p r
    have e6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e4 (density_pos (u r)).le)
      (pow_nonneg hr.1 n)
    refine e6.trans (le_of_eq ?_)
    rw [e5, show 5 * K * r - r ^ 2 / 2 = 5 * K * r + -(r ^ 2 / 2) by ring, Real.exp_add]
    ring
  have s2 : D * (y / L) * T ≤ ∫ r in (0 : ℝ)..R, r ^ n * F2 r := by
    rw [show D * (y / L) * T = ∫ r in (0 : ℝ)..R, D * (y / L) * (r ^ (n + 4) *
      Real.exp (-(r ^ 2 / 2)) * (V r ^ 2 + hat r * W r ^ 2)) from
        (intervalIntegral.integral_const_mul _ _).symm]
    refine intervalIntegral.integral_mono_on hR0
      ((continuous_const.mul (continuous_cost hW hV)).intervalIntegrable _ _)
      (((continuous_id.pow n).mul hF2).intervalIntegrable _ _) fun r hr => ?_
    have e1 := twist_le_dif hM.toFerromagnetic hab ht p hr.1
    have e5 : density (u r) = D * Real.exp (-(r ^ 2 / 2)) := density_update t p r
    have e6 : 0 ≤ V r ^ 2 + hat r * W r ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (hat_nonneg r) (sq_nonneg _))
    have e7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e1 e6) (density_pos (u r)).le) (pow_nonneg hr.1 n)
    refine le_trans (le_of_eq ?_) e7
    rw [e5]
    simp only [L, y]
    ring
  have s3 : D * z * g ≤ ∫ r in (0 : ℝ)..R, r ^ n * F1 r := by
    have e1 : ∫ r in (0 : ℝ)..2, r ^ n * F1 r ≤ ∫ r in (0 : ℝ)..R, r ^ n * F1 r := by
      refine intervalIntegral.integral_mono_interval le_rfl zero_le_two hR ?_
        (((continuous_id.pow n).mul hF1).intervalIntegrable _ _)
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr =>
        mul_nonneg (pow_nonneg hr.1.le n) (mul_nonneg (M.moment_pos a _).le (density_pos _).le))
    refine le_trans ?_ e1
    rw [show D * z * g = ∫ r in (0 : ℝ)..2, D * z * (r ^ n * Real.exp (-(r ^ 2 / 2))) from
      (intervalIntegral.integral_const_mul _ _).symm]
    refine intervalIntegral.integral_mono_on zero_le_two
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (((continuous_id.pow n).mul hF1).intervalIntegrable _ _) fun r hr => ?_
    have e2 := partition_mono hM.toFerromagnetic a ht p hr.1
    have e5 : density (u r) = D * Real.exp (-(r ^ 2 / 2)) := density_update t p r
    have e7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (density_pos (u r)).le)
      (pow_nonneg hr.1 n)
    refine le_trans (le_of_eq ?_) e7
    rw [e5]
    simp only [z, u]
    ring
  let η := θ * (x * A * L / y)
  have hη : 0 < η := by positivity
  have s4 := hh R W V hR hW hV hd η hη
  have s5 := push_sq_le hM hp hab ht p
  let q := M.pull ^ (-(2 / 3) : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos hp _
  have s6 : D * x * (A * η) ≤ θ * (A ^ 2 * L * (3 * K') / g * q) * (D * z * g) := by
    have e1 : x ^ 2 / y ≤ 3 * K * q * z := by
      rw [div_le_iff₀ hy]
      exact s5.trans_eq (by simp only [y, z, q, u]; ring)
    have e2 : D * x * (A * η) = θ * A ^ 2 * L * D * (x ^ 2 / y) := by
      simp only [η]
      ring
    rw [e2, hKK]
    refine (mul_le_mul_of_nonneg_left e1 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have s7 : D * x * (A * (T / η)) = θ⁻¹ * (D * (y / L) * T) := by
    simp only [η]
    field_simp
  have s8 : ∫ r in (0 : ℝ)..R, r ^ n * ((((θ * (A ^ 2 * L * (3 * K') / g * q)) • M.moment a 1 +
      θ⁻¹ • ((val (pderiv p φ) ^ 2 + bump p * val φ ^ 2) * M.dif a b (Sum.inr p) (Sum.inr p)) :
        C(P → ℝ, ℝ)) (u r)) * density (u r)) =
      θ * (A ^ 2 * L * (3 * K') / g * q) * (∫ r in (0 : ℝ)..R, r ^ n * F1 r) +
        θ⁻¹ * ∫ r in (0 : ℝ)..R, r ^ n * F2 r := by
    have hs1 : Continuous fun r => θ * (A ^ 2 * L * (3 * K') / g * q) * (r ^ n * F1 r) :=
      continuous_const.mul ((continuous_id.pow n).mul hF1)
    have hs2 : Continuous fun r => θ⁻¹ * (r ^ n * F2 r) :=
      continuous_const.mul ((continuous_id.pow n).mul hF2)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hs1.intervalIntegrable _ _) (hs2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    have e1 : bump p (u r) = hat r := by
      simp only [bump_apply, hat, u, Function.update_self]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      ContinuousMap.pow_apply, smul_eq_mul, e1, F1, F2, V, W]
    ring
  refine s1.trans (le_trans ?_ (le_of_eq s8.symm))
  have s9 := mul_le_mul_of_nonneg_left s4 (mul_pos hD hx).le
  have s10 := mul_le_mul_of_nonneg_left s3
    (by positivity : 0 ≤ θ * (A ^ 2 * L * (3 * K') / g * q))
  have s11 := mul_le_mul_of_nonneg_left s2 (inv_pos.mpr hθ).le
  have s12 : D * x * (A * (η + T / η)) = D * x * (A * η) + D * x * (A * (T / η)) := by ring
  rw [show cost n R W V = T from rfl, s12, s7] at s9
  linarith only [s9, s10, s11, s6]

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
