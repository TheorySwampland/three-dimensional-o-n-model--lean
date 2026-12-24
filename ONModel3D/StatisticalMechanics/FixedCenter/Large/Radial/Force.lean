module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Limit

/-! The variance of the squared forces under the law of the old spins,
uniform-phase-diagram/arm/radial.md, lines 145–160. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram Filter
open Projection
open scoped InnerProductSpace Topology

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] {N : ℕ+}

/-- The variance is the mean square after subtracting the mean. -/
theorem covariance_self_eq {H F : (I → Spin N) → ℝ} (hH : Continuous H) (hF : Continuous F) :
    covariance H F F = (∫ s, (F s - mean H F) ^ 2 * Real.exp (H s) ∂prior I N) / partition H := by
  have h1 : (∫ s, (F s - mean H F) ^ 2 * Real.exp (H s) ∂prior I N) / partition H =
      mean H fun s => F s * F s - 2 * mean H F * F s + mean H F ^ 2 := by
    rw [mean]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun s => by dsimp only; ring)
  have h2 : Continuous fun s => F s * F s := hF.mul hF
  have h3 : Continuous fun s => 2 * mean H F * F s := continuous_const.mul hF
  have h4 := LayerBridge.Capacity.mean_add H (F := fun s => F s * F s - 2 * mean H F * F s)
    (G := fun _ => mean H F ^ 2) (h2.sub h3) continuous_const hH
  have h5 := LayerBridge.Capacity.mean_sub H (F := fun s => F s * F s)
    (G := fun s => 2 * mean H F * F s) h2 h3 hH
  rw [h1, h4, h5, LayerBridge.Capacity.mean_const_mul, LayerBridge.Capacity.mean_const hH,
    covariance]
  ring

namespace Frame

variable (M : Frame I E P)

/-- The force on a new spin as a polynomial of the old spins. -/
def polePoly (a : Fin N) (p : P) (k : Fin N) : Poly I N :=
  C (M.strength p) * (X (M.left p, k) + X (M.right p, k)) + C (if k = a then M.pull else 0)

/-- The weighted sum of half the squared forces. -/
def squares (a : Fin N) (w : P → ℝ) (s : I → Spin N) : ℝ := ∑ p, w p * (‖M.pole a p s‖ ^ 2 / 2)

/-- The same sum as a polynomial. -/
def squaresPoly (a : Fin N) (w : P → ℝ) : Poly I N :=
  ∑ p, C (w p / 2) * ∑ k, M.polePoly a p k ^ 2

omit [Fintype I] [Fintype E] in
theorem ev_squaresPoly (a : Fin N) (w : P → ℝ) (s : I → Spin N) :
    ev (M.squaresPoly a w) s = M.squares a w s := by
  simp only [squaresPoly, squares, ev_sum, ev_mul, ev_C, ev_pow]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : ‖M.pole a p s‖ ^ 2 = ∑ k, ev (M.polePoly a p k) s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp only [polePoly, pole, ev_add, ev_mul, ev_C, ev_X]
  rw [h]
  ring

omit [Fintype I] [Fintype E] in
theorem continuous_squares (a : Fin N) (w : P → ℝ) : Continuous (M.squares a w) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (M.continuous_square a p)

variable [DecidableEq I] [DecidableEq P]

omit [DecidableEq I] [DecidableEq P] in
/-- The Cauchy–Schwarz inequality between a reading of the old spins and one of the lengths. -/
theorem gauss_cross_le (a : Fin N) (T : Poly I N) (φ : MvPolynomial P ℝ) (n : ℕ) (R : ℝ) :
    2 * gauss n R (val φ * M.moment a (old T)) ≤
      gauss n R (M.moment a (old (T ^ 2))) + gauss n R (val φ ^ 2 * M.moment a 1) := by
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  refine gauss_mono fun t _ _ => ?_
  let r := val φ t
  have h1 : 0 ≤ total (M.action a t) ((old T - C r) ^ 2) := by
    refine integral_nonneg fun σ => mul_nonneg ?_ (Real.exp_pos _).le
    rw [ev_pow]
    exact sq_nonneg _
  have h2 : (old T - C r : Poly (I ⊕ P) N) ^ 2 =
      old (T ^ 2) - C (2 * r) * old T + C (r ^ 2) * 1 := by
    rw [map_pow, C_mul, C_pow, show (C 2 : Poly (I ⊕ P) N) = 2 from map_ofNat C 2]
    ring
  rw [h2, total_add, total_sub, total_C_mul, total_C_mul] at h1
  simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.add_apply,
    ContinuousMap.pow_apply, smul_eq_mul, moment_apply]
  change 2 * (r * _) ≤ _ + r ^ 2 * _
  linarith only [h1]

/-- The variance bound for the squared forces. -/
theorem exists_square_variance {N : ℕ+} (hN : 2 ≤ (N : ℕ)) {d : ℕ} {k K c : ℝ} (hk : 0 ≤ k)
    (hc : SpinAt N (d + 2) k (2 * K) c) (hc0 : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ (I E P : Type) [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
      (M : Frame I E P), M.Admissible d k K → 0 < M.pull → ∀ (a : Fin N) (w : P → ℝ),
      covariance (M.grown a) (M.squares a w) (M.squares a w) ≤
        C * M.pull ^ (-(2 / 3) : ℝ) * ∑ p, w p ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_box_variance hN hk hc hc0
  refine ⟨C, hC, ?_⟩
  intro I E P _ _ _ _ _ M hM hp a w
  let H := M.grown a
  have hH : Continuous H := M.continuous_grown a
  let U := M.squares a w
  have hU : Continuous U := M.continuous_squares a w
  let u := mean H U
  let T : Poly I N := M.squaresPoly a w - MvPolynomial.C u
  have hT (s : I → Spin N) : ev T s = U s - u := by
    rw [ev_sub, ev_C, ev_squaresPoly]
  let Λ (R : ℝ) := gauss (P := P) ((N : ℕ) - 1) R
  let z := M.moment a (1 : Poly (I ⊕ P) N)
  let W := partition H
  have hW : 0 < W := LeeYang.partition_pos hH
  let V := ∫ s, (U s - u) ^ 2 * Real.exp (H s) ∂prior I N
  let q := C * M.pull ^ (-(2 / 3) : ℝ) * ∑ p, w p ^ 2
  have hint {F : (I → Spin N) → ℝ} (hF : Continuous F) :
      Integrable (fun s => F s * Real.exp (H s)) (prior I N) :=
    (hF.mul hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hT0 : ∫ s, ev T s * Real.exp (H s) ∂prior I N = 0 := by
    simp only [hT, sub_mul]
    rw [integral_sub (hint hU) (hint continuous_const), integral_const_mul]
    change _ - mean H U * partition H = 0
    rw [mean, div_mul_cancel₀ _ hW.ne', sub_self]
  let m := mass₁ N / mass₀ N
  have l0 : Tendsto (fun R => Λ R z) atTop (𝓝 (scale P N * W)) := by
    have h := M.tendsto_zeroth a 1
    simp only [map_one, ev_one, one_mul] at h
    exact h
  have l1 : Tendsto (fun R => Λ R (M.moment a (old T))) atTop (𝓝 0) := by
    have h := M.tendsto_zeroth a T
    rw [hT0, mul_zero] at h
    exact h
  have l2 : Tendsto (fun R => Λ R (M.moment a (old (T ^ 2)))) atTop (𝓝 (scale P N * V)) := by
    have h := M.tendsto_zeroth a (T ^ 2)
    simp only [ev_pow, hT] at h
    exact h
  have l3 : Tendsto (fun R => Λ R (val (blend w) * M.moment a (old T))) atTop
      (𝓝 (scale P N * V)) := by
    have h (R : ℝ) : Λ R (val (blend w) * M.moment a (old T)) =
        ∑ p, w p * Λ R (val (X p) * M.moment a (old T)) := by
      rw [blend, map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine (congrArg (Λ R) (ContinuousMap.ext fun t => ?_)).trans (LinearMap.map_smul (Λ R) (w p) _)
      simp only [map_mul, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [val_apply (MvPolynomial.C (w p)), eval_C]
      ring
    simp only [h]
    refine (tendsto_finsetSum _ fun p _ => (M.tendsto_first a T p).const_mul (w p)).mono_right
      (le_of_eq (congrArg 𝓝 ?_))
    have hcs (p : P) : Continuous fun s => w p * (ev T s * (m + ‖M.pole a p s‖ ^ 2 / 2)) :=
      continuous_const.mul ((continuous_ev T).mul (continuous_const.add (M.continuous_square a p)))
    have e1 : ∑ p, w p * (scale P N * ∫ s, ev T s * (m + ‖M.pole a p s‖ ^ 2 / 2) *
        Real.exp (H s) ∂prior I N) = scale P N * ∫ s, ∑ p, w p * (ev T s *
          (m + ‖M.pole a p s‖ ^ 2 / 2)) * Real.exp (H s) ∂prior I N := by
      rw [integral_finsetSum _ fun p _ => hint (hcs p), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_left_comm, ← integral_const_mul]
      exact congrArg _ (integral_congr_ae (ae_of_all _ fun s => by dsimp only; ring))
    refine e1.trans (congrArg _ ?_)
    have e2 (s : I → Spin N) : ∑ p, w p * (ev T s * (m + ‖M.pole a p s‖ ^ 2 / 2)) *
        Real.exp (H s) = (U s - u) ^ 2 * Real.exp (H s) +
          (m * ∑ p, w p + u) * (ev T s * Real.exp (H s)) := by
      have e3 : ∑ p, w p * (ev T s * (m + ‖M.pole a p s‖ ^ 2 / 2)) =
          ev T s * (m * ∑ p, w p + U s) := by
        simp only [U, squares, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [← Finset.sum_mul, e3, hT]
      ring
    simp only [e2]
    have hsq : Continuous fun s => (U s - u) ^ 2 := (hU.sub continuous_const).pow 2
    rw [integral_add (hint hsq) ((hint (continuous_ev T)).const_mul _), integral_const_mul, hT0,
      mul_zero, add_zero]
  have l4 : ∃ x : ℝ, Tendsto (fun R => Λ R (val (blend w) * z)) atTop (𝓝 x) := by
    refine ⟨∑ p, w p * (scale P N * ∫ s, ev (1 : Poly I N) s * (m + ‖M.pole a p s‖ ^ 2 / 2) *
      Real.exp (H s) ∂prior I N), ?_⟩
    have h (R : ℝ) : Λ R (val (blend w) * z) = ∑ p, w p * Λ R (val (X p) * M.moment a (old 1)) := by
      rw [blend, map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine (congrArg (Λ R) (ContinuousMap.ext fun t => ?_)).trans (LinearMap.map_smul (Λ R) (w p) _)
      simp only [map_mul, map_one, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [val_apply (MvPolynomial.C (w p)), eval_C]
      ring
    simp only [h]
    exact tendsto_finsetSum _ fun p _ => (M.tendsto_first a 1 p).const_mul (w p)
  obtain ⟨x, l4⟩ := l4
  have hs : 0 < scale P N := scale_pos
  have hsW : scale P N * W ≠ 0 := (mul_pos hs hW).ne'
  let r (R : ℝ) := Λ R (val (blend w) * z) / Λ R z
  have l5 : Tendsto r atTop (𝓝 (x / (scale P N * W))) := l4.div l0 hsW
  have l6 := ((l3.sub (l5.mul l1)).const_mul 2)
  have l7 := l2.add (l0.const_mul q)
  have h0 : ∀ᶠ R in atTop, 2 * (Λ R (val (blend w) * M.moment a (old T)) -
      r R * Λ R (M.moment a (old T))) ≤ Λ R (M.moment a (old (T ^ 2))) + q * Λ R z := by
    filter_upwards [eventually_ge_atTop 2, l0.eventually_ne hsW] with R hR hz
    have e1 (G : C(P → ℝ, ℝ)) : Λ R (val (blend w - MvPolynomial.C (r R)) * G) =
        Λ R (val (blend w) * G) - r R * Λ R G := by
      rw [map_sub, sub_mul, map_sub]
      congr 1
      refine (congrArg (Λ R) (ContinuousMap.ext fun t => ?_)).trans (LinearMap.map_smul (Λ R) (r R) G)
      rw [ContinuousMap.mul_apply, val_apply, eval_C]
      rfl
    have e2 : Λ R (val (blend w - MvPolynomial.C (r R)) * z) = 0 := by
      rw [e1, div_mul_cancel₀ _ hz, sub_self]
    have e3 := hb I E P M hM hp a R hR w (r R) e2
    have e4 := M.gauss_cross_le a T (blend w - MvPolynomial.C (r R)) ((N : ℕ) - 1) R
    have e5 := e1 (M.moment a (old T))
    change 2 * Λ R (val (blend w - MvPolynomial.C (r R)) * M.moment a (old T)) ≤ _ at e4
    rw [e5] at e4
    exact e4.trans (add_le_add_right e3 _)
  have h1 := le_of_tendsto_of_tendsto l6 l7 h0
  rw [mul_zero, sub_zero] at h1
  have h2 : V ≤ q * W := by
    refine le_of_mul_le_mul_left ?_ hs
    linarith only [h1]
  change covariance H U U ≤ q
  rw [covariance_self_eq hH hU, div_le_iff₀ hW]
  exact h2

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
