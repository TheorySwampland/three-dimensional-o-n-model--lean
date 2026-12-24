module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Variance

/-! The variance of a visible polynomial in a homogeneous field with a
visible polynomial potential, center/transport.md, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Plane (magnet split)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : ℝ} {B F : Poly I N}

/-- The centred polynomial. -/
def centre (S F : Poly I N) : Poly I N := F - C (mean (ev S) (ev F))

theorem mean_eq (S F : Poly I N) : mean (ev S) (ev F) = total S F / partition (ev S) := rfl

theorem total_centre (S F : Poly I N) : total S (centre S F) = 0 := by
  have hz := (LeeYang.partition_pos (continuous_ev S)).ne'
  have hc : total S (C (mean (ev S) (ev F))) = mean (ev S) (ev F) * partition (ev S) := by
    simp only [total, ev_C, integral_const_mul, partition]
  rw [centre, total_sub, hc, mean_eq, div_mul_cancel₀ _ hz, sub_self]

theorem covariance_eq_mass (S F : Poly I N) :
    covariance (ev S) (ev F) (ev F) = mass S (evC (centre S F) ^ 2) / partition (ev S) := by
  let c := mean (ev S) (ev F)
  have hz := (LeeYang.partition_pos (continuous_ev S)).ne'
  have h1 : mass S (evC (centre S F) ^ 2) = total S (F * F) - 2 * c * total S F +
      c ^ 2 * partition (ev S) := by
    have he : evC (centre S F) ^ 2 = evC (F * F - (2 * c) • F + C (c ^ 2)) := by
      rw [← map_pow]
      congr 1
      rw [centre, smul_eq_C_mul, C_mul, C_pow, show (C 2 : Poly I N) = 2 from map_ofNat C 2]
      ring
    have hs : total S ((2 * c) • F) = 2 * c * total S F := by
      simp only [total, ev_smul, mul_assoc, integral_const_mul]
    have hc : total S (C (c ^ 2)) = c ^ 2 * partition (ev S) := by
      simp only [total, ev_C, integral_const_mul, partition]
    rw [he, mass_ev, total_add, total_sub, hs, hc]
  have h2 : total S F = c * partition (ev S) := by
    rw [show c = total S F / partition (ev S) from rfl, div_mul_cancel₀ _ hz]
  have h3 : mean (ev S) (fun σ => ev F σ * ev F σ) = total S (F * F) / partition (ev S) := by
    simp only [mean, total, ev_mul]
  rw [covariance, h3, h1, h2]
  change _ - c * c = _
  field_simp
  ring

theorem pderiv_centre (S F : Poly I N) (x : I × Fin N) : pderiv x (centre S F) = pderiv x F := by
  rw [centre, map_sub, pderiv_C, sub_zero]

theorem centre_visible {S : Poly I N} (hF : F ∈ visible I a b) : centre S F ∈ visible I a b :=
  sub_mem hF ((visible I a b).algebraMap_mem _)

theorem continuous_magnet (hab : a ≠ b) (hB : B ∈ visible I a b) {h : I → ℝ} (i : I) :
    Continuous fun σ => magnet a b u v J h σ i :=
  (condition hab (act a u v J h B) (evC (X (i, a)))).continuous.congr
    fun σ => condition_first hab hB i σ

theorem continuous_split (hab : a ≠ b) (hB : B ∈ visible I a b) {h : I → ℝ} (i j : I) :
    Continuous fun σ => split a b u v J h σ i j :=
  (condition hab (act a u v J h B) (evC (pairing a b i j))).continuous.congr
    fun σ => condition_pairing hab hB i j σ

/-- The variance of a visible polynomial is bounded by its gradient. -/
theorem variance_le (hab : a ≠ b) (hB : B ∈ visible I a b) (hF : F ∈ visible I a b)
    (hJ : ∀ e, 0 ≤ J e) {κ : ℝ} (hκ : 0 ≤ κ) (hh : 2 * κ < h) (hc : Curved a b B κ) :
    covariance (ev (act a u v J (fun _ => h) B)) (ev F) (ev F) ≤
      1 / (h - 2 * κ) * mean (ev (act a u v J (fun _ => h) B))
        (fun σ => ∑ i, ∑ k ∈ outside a b, ev (pderiv (i, k) F) σ ^ 2) := by
  classical
  let S := act a u v J (fun _ => h) B
  let d := h - 2 * κ
  have hd : 0 < d := sub_pos.mpr hh
  have hh0 : 0 < h := (mul_nonneg two_pos.le hκ).trans_lt hh
  have hz := LeeYang.partition_pos (continuous_ev S)
  let G (p : Poly I N) (σ : I → Spin N) := ∑ i, ∑ k ∈ outside a b, ev (pderiv (i, k) p) σ ^ 2
  let P (p : Poly I N) (σ : I → Spin N) := ∑ i, magnet a b u v J (fun _ => h) σ i *
    ∑ k ∈ outside a b, ev (pderiv (i, k) p) σ ^ 2
  have hG (p : Poly I N) : Continuous (G p) := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun k _ => (continuous_ev _).pow 2
  have hP (p : Poly I N) : Continuous (P p) := continuous_finsetSum _ fun i _ =>
    (continuous_magnet hab hB i).mul (continuous_finsetSum _ fun k _ => (continuous_ev _).pow 2)
  have hm0 (σ : I → Spin N) (i : I) := Plane.magnet_nonneg (a := a) (b := b) (u := u) (v := v)
    (h := fun _ => h) hJ (fun _ => hh0.le) σ i
  have hPG (p : Poly I N) (σ : I → Spin N) : P p σ ≤ G p σ := Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_left (Finset.sum_nonneg fun k _ => sq_nonneg _) (magnet_le_one σ i)
  let K := 1 / d * ∫ σ, G F σ * Real.exp (ev S σ) ∂prior I N
  have hK : 0 ≤ K := mul_nonneg (one_div_pos.mpr hd).le (integral_nonneg fun σ =>
    mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
      (Real.exp_pos _).le)
  have hF' := centre_visible (S := S) hF
  have hmain : mass S (evC (centre S F) ^ 2) ≤ K := by
    refine mass_sq_le hab (coercive_act hab hB hJ hh0 fun _ => le_rfl) hF' (total_centre S F) hK
      fun ψ hψ => ?_
    have hq : d * ∫ σ, P ψ σ * Real.exp (ev S σ) ∂prior I N ≤ mass S (flux hab S ψ ^ 2) := by
      refine le_trans ?_ (rest_le_flux hab hB hψ hJ fun _ => hh0.le)
      rw [← integral_const_mul]
      refine integral_mono ((integrable_weight S (hP ψ)).const_mul _)
        (integrable_weight S (rest hab u v J (fun _ => h) B ψ).continuous) fun σ => ?_
      have hr := rest_ge (u := u) (v := v) (ψ := ψ) hab hB hJ (fun _ => hh0.le) hκ hc σ
      have hs : 0 ≤ ∑ i, ∑ j, split a b u v J (fun _ => h) σ i j * ∑ k ∈ outside a b,
          ∑ l ∈ outside a b, ev (pderiv (i, k) (pderiv (j, l) ψ)) σ ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg
          (Plane.split_nonneg hJ (fun _ => hh0.le) σ i j) (Finset.sum_nonneg fun k _ =>
            Finset.sum_nonneg fun l _ => sq_nonneg _)
      dsimp only
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine le_trans (le_of_eq ?_) ((le_add_of_nonneg_right hs).trans hr)
      simp only [P, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    refine le_sqrt_mul_sqrt hK ((mul_nonneg hd.le (integral_nonneg fun σ => mul_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (hm0 σ i) (Finset.sum_nonneg fun k _ =>
        sq_nonneg _)) (Real.exp_pos _).le)).trans hq) fun t ht => ?_
    have hle : 2 * mass S (evC (centre S F) * flux hab S ψ) ≤
        t / d * ∫ σ, P F σ * Real.exp (ev S σ) ∂prior I N +
          d / t * ∫ σ, P ψ σ * Real.exp (ev S σ) ∂prior I N := by
      let Y (σ : I → Spin N) := ∑ i, magnet a b u v J (fun _ => h) σ i * ∑ k ∈ outside a b,
        ev (pderiv (i, k) (centre S F)) σ * ev (pderiv (i, k) ψ) σ
      have hY : Continuous Y := continuous_finsetSum _ fun i _ =>
        (continuous_magnet hab hB i).mul (continuous_finsetSum _ fun k _ =>
          (continuous_ev _).mul (continuous_ev _))
      rw [mass_flux_magnet hab hB hF' hψ, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_add ((integrable_weight S (hP F)).const_mul _)
          ((integrable_weight S (hP ψ)).const_mul _)]
      refine integral_mono ((integrable_weight S hY).const_mul _)
        (((integrable_weight S (hP F)).const_mul _).add
          ((integrable_weight S (hP ψ)).const_mul _)) fun σ => ?_
      have hp : 2 * Y σ ≤ t / d * P F σ + d / t * P ψ σ := by
        simp only [Y, P, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [pderiv_centre]
        have hr : 0 < t / d := div_pos ht hd
        have hxy : 2 * (ev (pderiv (i, k) F) σ * ev (pderiv (i, k) ψ) σ) ≤
            t / d * ev (pderiv (i, k) F) σ ^ 2 + d / t * ev (pderiv (i, k) ψ) σ ^ 2 := by
          rw [show d / t = (t / d)⁻¹ from (inv_div t d).symm]
          have h1 := sq_nonneg (t / d * ev (pderiv (i, k) F) σ - ev (pderiv (i, k) ψ) σ)
          have h2 := mul_nonneg (inv_nonneg.mpr hr.le) h1
          have h3 : (t / d)⁻¹ * (t / d * ev (pderiv (i, k) F) σ - ev (pderiv (i, k) ψ) σ) ^ 2 =
              t / d * ev (pderiv (i, k) F) σ ^ 2 + (t / d)⁻¹ * ev (pderiv (i, k) ψ) σ ^ 2 -
                2 * (ev (pderiv (i, k) F) σ * ev (pderiv (i, k) ψ) σ) := by
            field_simp
            ring
          linarith only [h2, h3]
        have := mul_le_mul_of_nonneg_left hxy (hm0 σ i)
        linarith only [this]
      have := mul_le_mul_of_nonneg_right hp (Real.exp_pos (ev S σ)).le
      change 2 * (Y σ * Real.exp (ev S σ)) ≤ t / d * (P F σ * Real.exp (ev S σ)) +
        d / t * (P ψ σ * Real.exp (ev S σ))
      linarith only [this]
    have h1 : t / d * ∫ σ, P F σ * Real.exp (ev S σ) ∂prior I N ≤ t * K := by
      have := integral_mono (integrable_weight S (hP F)) (integrable_weight S (hG F))
        fun σ => mul_le_mul_of_nonneg_right (hPG F σ) (Real.exp_pos (ev S σ)).le
      calc _ ≤ t / d * ∫ σ, G F σ * Real.exp (ev S σ) ∂prior I N :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by
            simp only [K]
            ring
    have h2 : d / t * ∫ σ, P ψ σ * Real.exp (ev S σ) ∂prior I N ≤
        mass S (flux hab S ψ ^ 2) / t := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hq ht.le
    linarith only [hle, h1, h2]
  rw [covariance_eq_mass]
  refine (div_le_div_of_nonneg_right hmain hz.le).trans_eq ?_
  exact mul_div_assoc _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
