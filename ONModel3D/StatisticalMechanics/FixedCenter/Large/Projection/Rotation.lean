module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Turn
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Dyadic

/-! The variance of the sum of squares of a coordinate transverse to the
field, uniform-phase-diagram/arm/rotation.md, (1), before the mixed readings
are estimated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Plane (magnet split pair triple)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : ℝ}

/-- The mixed readings with weights. -/
def burden (a b : Fin N) (u v : E → I) (J : E → ℝ) (h : ℝ) (f : I → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ i, ∑ j, f i ^ 2 * (triple a b u v J (fun _ => h) σ i i j ^ 2 /
    split a b u v J (fun _ => h) σ i j)

theorem burden_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : 0 ≤ h) (f : I → ℝ) (σ : I → Spin N) :
    0 ≤ burden a b u v J h f σ :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
    (div_nonneg (sq_nonneg _) (Plane.split_nonneg hJ (fun _ => hh) σ i j))

theorem continuous_triple (hab : a ≠ b) (i k j : I) :
    Continuous fun σ => triple a b u v J (fun _ => h) σ i k j :=
  (condition hab (act a u v J (fun _ => h) 0) (evC (X (i, a) * X (k, b) * X (j, b)))).continuous.congr
    fun σ => condition_triple hab (zero_mem _) i k j σ

theorem continuous_pair (hab : a ≠ b) (i j : I) :
    Continuous fun σ => pair a b u v J (fun _ => h) σ i j :=
  (condition hab (act a u v J (fun _ => h) 0) (evC (X (i, b) * X (j, b)))).continuous.congr
    fun σ => condition_pair hab _ i j σ

/-- The mixed readings are bounded, so their weighted sum is integrable. -/
theorem integrable_burden (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : 0 < h) (f : I → ℝ)
    (S : Poly I N) : Integrable (fun σ => burden a b u v J h f σ * Real.exp (ev S σ))
      (prior I N) := by
  let R (σ : I → Spin N) := 1 / h * (8 / 9 * Fintype.card I +
    1 / 9 * (h * ∑ i, ∑ j, pair a b u v J (fun _ => h) σ i j ^ 4))
  have hR : Continuous R := continuous_const.mul (continuous_const.add (continuous_const.mul
    (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_pair hab i j).pow 4))))
  have hd (σ : I → Spin N) : Response.debt a b u v J (fun _ => h) σ ≤ R σ := by
    have := Response.debt_le (r := 1) hJ hh one_pos
      (Plane.split_pair_le (a := a) (b := b) (u := u) (v := v) hJ fun _ => hh.le) σ
    simp only [one_pow, div_one, one_mul] at this
    simp only [R]
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hh, mul_comm]
    exact this
  let D := ∑ i, f i ^ 2
  have hs (σ : I → Spin N) (i j : I) := div_nonneg (sq_nonneg (triple a b u v J (fun _ => h) σ i i j))
    (Plane.split_nonneg (a := a) (b := b) (u := u) (v := v) hJ (fun _ => hh.le) σ i j)
  have hb (σ : I → Spin N) : burden a b u v J h f σ ≤ D * R σ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd σ) (Finset.sum_nonneg fun i _ => sq_nonneg _))
    rw [burden, Response.debt, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => f i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)) (Finset.sum_nonneg fun j _ => hs σ i j)
  have hm : Measurable (burden a b u v J h f) := Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul
      (((continuous_triple hab i i j).measurable.pow_const 2).div
        (continuous_split (B := 0) hab (zero_mem _) i j).measurable)
  refine Integrable.mono' (integrable_weight S (F := fun σ => D * R σ) (continuous_const.mul hR))
    (hm.mul (continuous_ev S).rexp.measurable).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (burden_nonneg hJ hh.le f σ) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (hb σ) (Real.exp_pos _).le

theorem curved_zero (a b : Fin N) : Curved (I := I) a b 0 0 := fun σ w => by
  simp

/-- The pairing of the squares with the conditional drift. -/
theorem mass_squares [DecidableEq I] (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (f : I → ℝ)
    (h : I → ℝ) (r : ℝ) {ψ : Poly I N} (hψ : ψ ∈ visible I a b) :
    mass (act a u v J h 0) (evC (squares c f - C r) * flux hab (act a u v J h 0) ψ) =
      ∫ σ, (∑ i, ∑ j, triple a b u v J h σ i i j * (f i * ev (pderiv (j, c) (pderiv (i, c) ψ)) σ)) *
        Real.exp (ev (act a u v J h 0) σ) ∂prior I N := by
  let S := act a u v J h (0 : Poly I N)
  have hco : c ∈ outside a b := mem_outside.mpr ⟨hca, hcb⟩
  have hF : squares c f - C r ∈ visible I a b :=
    sub_mem (squares_visible hca hcb f) ((visible I a b).algebraMap_mem _)
  have h1 (i : I) : ∑ k ∈ outside a b, total S (X (i, a) * (pderiv (i, k) (squares c f - C r) *
      pderiv (i, k) ψ)) = ∑ j, total S (X (i, a) * X (i, b) * X (j, b) *
        (C (f i) * pderiv (j, c) (pderiv (i, c) ψ))) := by
    have h2 (k : Fin N) (hk : k ∈ outside a b) (hkc : k ≠ c) :
        total S (X (i, a) * (pderiv (i, k) (squares c f - C r) * pderiv (i, k) ψ)) = 0 := by
      rw [map_sub, pderiv_C, sub_zero, pderiv_squares, ite_eq_right hkc.symm, zero_mul, mul_zero]
      simp [total]
    have h3 := total_turn (u := u) (v := v) (J := J) hab hca hcb.symm h
      (mul_mem ((visible I a b).algebraMap_mem (f i)) (visible_pderiv hψ (i, c))) i
    rw [Finset.sum_eq_single c h2 (fun hn => (hn hco).elim), map_sub, pderiv_C, sub_zero,
      pderiv_squares, ite_eq_left rfl]
    refine Eq.trans (congrArg _ ?_) (h3.trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_))
    · change _ = X (i, a) * X (i, c) * (C (f i) * pderiv (i, c) ψ)
      ring
    · change X (i, a) * X (i, b) * X (j, b) * pderiv (j, c) (C (f i) * pderiv (i, c) ψ) = _
      rw [pderiv_C_mul]
  have h4 (i j : I) := mass_condition hab S (mul_mem ((visible I a b).algebraMap_mem (f i))
    (visible_pderiv (visible_pderiv hψ (i, c)) (j, c))) (X (i, a) * X (i, b) * X (j, b))
  rw [mass_flux hab hF ψ, Finset.sum_congr rfl fun i _ => h1 i]
  have h5 : ∑ i, ∑ j, total S (X (i, a) * X (i, b) * X (j, b) *
      (C (f i) * pderiv (j, c) (pderiv (i, c) ψ))) =
      mass S (∑ i, ∑ j, condition hab S (evC (X (i, a) * X (i, b) * X (j, b))) *
        evC (C (f i) * pderiv (j, c) (pderiv (i, c) ψ))) := by
    simp only [mass_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (h4 i j).symm
  rw [h5]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, evC_apply, ev_mul, ev_C, S,
    condition_triple hab (zero_mem _)]

/-- The variance of a weighted sum of squares of one coordinate. -/
theorem variance_squares_le (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hJ : ∀ e, 0 ≤ J e)
    (hh : 0 < h) (f : I → ℝ) :
    covariance (ev (act a u v J (fun _ => h) 0)) (ev (squares c f)) (ev (squares c f)) ≤
      mean (ev (act a u v J (fun _ => h) (0 : Poly I N))) (burden a b u v J h f) := by
  classical
  let S := act a u v J (fun _ => h) (0 : Poly I N)
  have hz := LeeYang.partition_pos (continuous_ev S)
  have hF := squares_visible (I := I) hca hcb f
  let K := ∫ σ, burden a b u v J h f σ * Real.exp (ev S σ) ∂prior I N
  have hK : 0 ≤ K := integral_nonneg fun σ => mul_nonneg (burden_nonneg hJ hh.le f σ)
    (Real.exp_pos _).le
  have hmain : mass S (evC (centre S (squares c f)) ^ 2) ≤ K := by
    refine mass_sq_le hab (coercive_act hab (zero_mem _) hJ hh fun _ => le_rfl)
      (centre_visible (S := S) hF) (total_centre S _) hK fun ψ hψ => ?_
    let Q (σ : I → Spin N) := ∑ i, ∑ j, split a b u v J (fun _ => h) σ i j *
      ev (pderiv (j, c) (pderiv (i, c) ψ)) σ ^ 2
    let Y (σ : I → Spin N) := ∑ i, ∑ j, triple a b u v J (fun _ => h) σ i i j *
      (f i * ev (pderiv (j, c) (pderiv (i, c) ψ)) σ)
    have hQ : Continuous Q := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_split (B := 0) hab (zero_mem _) i j).mul ((continuous_ev _).pow 2)
    have hY : Continuous Y := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_triple hab i i j).mul (continuous_const.mul (continuous_ev _))
    have hQ0 (σ : I → Spin N) : 0 ≤ Q σ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (Plane.split_nonneg hJ (fun _ => hh.le) σ i j) (sq_nonneg _)
    have hq : ∫ σ, Q σ * Real.exp (ev S σ) ∂prior I N ≤ mass S (flux hab S ψ ^ 2) := by
      refine le_trans ?_ (rest_le_flux hab (zero_mem _) hψ hJ fun _ => hh.le)
      refine integral_mono (integrable_weight S hQ)
        (integrable_weight S (rest hab u v J (fun _ => h) 0 ψ).continuous) fun σ => ?_
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (rest_ge (u := u) (v := v) (ψ := ψ) hab
        (zero_mem _) hJ (fun _ => hh.le) le_rfl (curved_zero a b) σ)) (Real.exp_pos _).le
      have h1 : 0 ≤ ∑ i, magnet a b u v J (fun _ => h) σ i * ((h - 2 * 0) * ∑ k ∈ outside a b,
          ev (pderiv (i, k) ψ) σ ^ 2) := Finset.sum_nonneg fun i _ =>
        mul_nonneg (Plane.magnet_nonneg hJ (fun _ => hh.le) σ i) (mul_nonneg (by simpa using hh.le)
          (Finset.sum_nonneg fun k _ => sq_nonneg _))
      refine le_trans ?_ (le_add_of_nonneg_left h1)
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (Plane.split_nonneg hJ (fun _ => hh.le) σ i j)
      have hco : c ∈ outside a b := mem_outside.mpr ⟨hca, hcb⟩
      rw [pderiv_comm (j, c) (i, c) ψ]
      exact (Finset.single_le_sum (f := fun l => ev (pderiv (i, c) (pderiv (j, l) ψ)) σ ^ 2)
        (fun l _ => sq_nonneg _) hco).trans (Finset.single_le_sum (f := fun k =>
          ∑ l ∈ outside a b, ev (pderiv (i, k) (pderiv (j, l) ψ)) σ ^ 2)
            (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) hco)
    refine le_sqrt_mul_sqrt hK ((integral_nonneg fun σ => mul_nonneg (hQ0 σ)
      (Real.exp_pos _).le).trans hq) fun t ht => ?_
    have hle : 2 * mass S (evC (centre S (squares c f)) * flux hab S ψ) ≤
        t * K + (∫ σ, Q σ * Real.exp (ev S σ) ∂prior I N) / t := by
      have hB := integrable_burden (u := u) (v := v) hab hJ hh f S
      rw [centre, mass_squares hab hca hcb f _ _ hψ, div_eq_mul_inv, mul_comm _ t⁻¹,
        ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hB.const_mul _) ((integrable_weight S hQ).const_mul _)]
      refine integral_mono ((integrable_weight S hY).const_mul _)
        ((hB.const_mul _).add ((integrable_weight S hQ).const_mul _)) fun σ => ?_
      have hp : 2 * Y σ ≤ t * burden a b u v J h f σ + t⁻¹ * Q σ := by
        simp only [Y, Q, burden, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hs0 := Plane.split_nonneg (a := a) (b := b) (u := u) (v := v) hJ (fun _ => hh.le) σ i j
        rcases hs0.eq_or_lt with hs | hs
        · rw [triple_eq_zero hJ hh.le σ i j hs.symm, ← hs]
          simp
        · let T := triple a b u v J (fun _ => h) σ i i j
          let M := split a b u v J (fun _ => h) σ i j
          let x := ev (pderiv (j, c) (pderiv (i, c) ψ)) σ
          have hM : 0 < M := hs
          have h1 : 0 ≤ (t * (f i * T) - M * x) ^ 2 / (t * M) := by positivity
          have h2 : (t * (f i * T) - M * x) ^ 2 / (t * M) =
              t * (f i ^ 2 * (T ^ 2 / M)) + t⁻¹ * (M * x ^ 2) - 2 * (T * (f i * x)) := by
            field_simp
            ring
          change 2 * (T * (f i * x)) ≤ t * (f i ^ 2 * (T ^ 2 / M)) + t⁻¹ * (M * x ^ 2)
          linarith only [h1, h2]
      have := mul_le_mul_of_nonneg_right hp (Real.exp_pos (ev S σ)).le
      change 2 * (Y σ * Real.exp (ev S σ)) ≤ t * (burden a b u v J h f σ * Real.exp (ev S σ)) +
        t⁻¹ * (Q σ * Real.exp (ev S σ))
      linarith only [this]
    exact hle.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hq ht.le))
  rw [covariance_eq_mass]
  exact div_le_div_of_nonneg_right hmain hz.le

/-- The input of the power bound for the magnetization. -/
theorem projected {β : ℝ} (hβ : 0 ≤ β) {e b c : Fin N} (heb : e ≠ b) (hcb : c ≠ b) (hce : c ≠ e) :
    Response.Projected β e b c := by
  intro k h hh _
  have hS : ev (act e Prod.fst (target (dyadicProjection k)) (fun _ => β) (fun _ => h) 0) =
      Response.tilt β (dyadicProjection k) e h := by
    rw [Response.tilt_eq_energy]
    funext σ
    rw [ev_act]
    simp [Plane.energy]
  have hF : ev (squares c fun _ => 2) = Response.square (T := DyadicTorus k) c := by
    funext σ
    simp [squares, Response.square]
  have hm := variance_squares_le (u := Prod.fst) (v := target (dyadicProjection k))
    (J := fun _ => β) heb hce hcb (fun _ => hβ) hh fun _ => 2
  rw [hS, hF] at hm
  refine hm.trans_eq ?_
  rw [← LayerBridge.Capacity.mean_const_mul]
  refine congrArg _ (funext fun σ => ?_)
  simp only [burden, Response.debt, Finset.mul_sum]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
