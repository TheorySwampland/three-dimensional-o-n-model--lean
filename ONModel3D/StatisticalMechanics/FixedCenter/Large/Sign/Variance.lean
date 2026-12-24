module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Lower
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The variance of a visible polynomial is bounded by its gradient with the
conditional hidden pairs as weights, uniform-phase-diagram/center/sign.md,
lines 121–127. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_sub mean_const_mul mean_const)
open Projection (Poly ev visible outside mem_outside ev_mul ev_X ev_add ev_sub ev_sum ev_C
  continuous_ev evC evC_apply visible_pderiv lift norm_lift_sq)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N} {V ψ F : Poly I N}
  {A : I → I → ℝ} {c : I → ℝ} {κ : ℝ}

/-- The averaged hidden weight as a reading. -/
def massC (a : Fin N) (A : I → I → ℝ) : C(I → Spin N, ℝ) :=
  hiddenC a (mass A) continuous_mass

/-- The full weight integrates readings without hidden signs like the averaged weight. -/
theorem integral_blind (hV : V ∈ visible I a a) {G : C(I → Spin N, ℝ)} (hG : Blind a G) :
    ∫ σ, G σ * Real.exp (ev (hiddenPoly a A + V) σ) ∂prior I N = totalL V (G * massC a A) := by
  have hb : Blind a fun σ => G σ * Real.exp (ev V σ) := fun ε σ => by
    simp only [hG ε σ, blind_ev hV ε σ]
  have h := integral_spread hb (G.continuous.mul (continuous_ev V).rexp) (continuous_energy A).rexp
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [ev_add, ev_hiddenPoly, Real.exp_add]
    ring
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change G σ * Real.exp (ev V σ) * mass A (hidden a σ) =
      G σ * mass A (hidden a σ) * Real.exp (ev V σ)
    ring

/-- The first identity of (4) for a visible polynomial and a gradient. -/
theorem pairing_eq (hs : ∀ i j, A i j = A j i) (hV : V ∈ visible I a a)
    (hF : F ∈ visible I a a) (hψ : ψ ∈ visible I a a) :
    totalL V (evC F * slantC a A c V ψ * massC a A) =
      ∑ i, ∑ k ∈ outside a a, reading a V (first A c i) (grad ψ i k * pderiv (i, k) F) := by
  have hn := fun i => continuous_first (A := A) (c := c) i
  rw [part hs hn continuous_mass (flow_first hs hV) (grad_visible hψ) hF,
    reading_eq V _ continuous_mass, Finset.sum_congr rfl fun j _ => reading_eq V _ (hn j),
    ← map_sum, ← map_sub]
  refine congrArg _ (ContinuousMap.ext fun σ => ?_)
  let x := hidden a σ
  have hm : mass A x ≠ 0 := (mass_pos x).ne'
  simp only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply, evC_apply,
    ev_mul]
  change ev F σ * (ev (height a c (grad ψ)) σ -
    (∑ j, first A c j x * ev (gain a A V (grad ψ) j) σ) / mass A x) * mass A x =
      ev F σ * ev (height a c (grad ψ)) σ * mass A x -
        ∑ j, ev F σ * ev (gain a A V (grad ψ) j) σ * first A c j x
  have h : ∑ j, ev F σ * ev (gain a A V (grad ψ) j) σ * first A c j x =
      ev F σ * ∑ j, first A c j x * ev (gain a A V (grad ψ) j) σ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  field_simp

theorem centred_le (hab : a ≠ b) (M : Table A c) (hA : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j = A j i) (hc : ∀ i, 0 < c i) (hκ : 0 ≤ κ)
    (hκc : ∀ i, κ * ∑ j, c j < c i) (hV : V ∈ visible I a a) (hb : Curved a A V κ)
    (hF : F ∈ visible I a a) (h0 : totalL V (evC F * massC a A) = 0) :
    totalL V (evC F ^ 2 * massC a A) ≤ ∑ i, ∑ k ∈ outside a a, (c i - κ * ∑ j, c j)⁻¹ *
      reading a V (first A c i) (pderiv (i, k) F * pderiv (i, k) F) := by
  let S : Poly I N := hiddenPoly a A + V
  let W : C(I → Spin N, ℝ) := massC a A * Projection.weight V
  have hS0 : ∫ σ, ev F σ * Real.exp (ev S σ) ∂prior I N = 0 := by
    rw [← h0]
    exact integral_blind hV (G := evC F) (blind_ev hF)
  obtain ⟨s, hs'⟩ := steady_action A hV
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let K := ‖W‖ + 1
  have hK : 0 < K := by positivity
  obtain ⟨ψ, hψ, hε⟩ := exists_flux hab hs' (coercive_action hA hc hV) hF hS0
    (Real.sqrt_pos.mpr (div_pos hδ hK))
  let R := slantC a A c V ψ
  have hR : flux a c S ψ = R := ContinuousMap.ext fun σ => flux_action hs hV hψ σ
  rw [hR] at hε
  let B := ∑ i, ∑ k ∈ outside a a, (c i - κ * ∑ j, c j)⁻¹ *
      reading a V (first A c i) (pderiv (i, k) F * pderiv (i, k) F)
  have h1 : totalL V ((evC F - R) ^ 2 * massC a A) ≤ δ := by
    have h2 : totalL V ((evC F - R) ^ 2 * massC a A) ≤ K * ‖lift (evC F - R)‖ ^ 2 := by
      rw [norm_lift_sq, ← integral_const_mul]
      refine integral_mono (Projection.integrable_weight V (ContinuousMap.continuous _))
        ((integrable_of_continuous (((evC F - R).continuous).pow 2)).const_mul _) fun σ => ?_
      have h3 : W σ ≤ K := ((le_abs_self _).trans (W.norm_coe_le_norm σ)).trans
        (le_add_of_nonneg_right zero_le_one)
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((evC F - R) σ))
      refine le_trans (le_of_eq ?_) h4
      change (evC F - R) σ ^ 2 * mass A (hidden a σ) * Real.exp (ev V σ) =
        mass A (hidden a σ) * Real.exp (ev V σ) * (evC F - R) σ ^ 2
      ring
    refine h2.trans ?_
    have h5 := (Real.lt_sqrt (norm_nonneg _)).mp hε
    rw [lt_div_iff₀ hK] at h5
    linarith only [h5]
  have h2 : 2 * totalL V (evC F * R * massC a A) ≤ totalL V (massC a A * R ^ 2) + B := by
    have h3 := square_ge M hA hs (fun i => (hc i).le) hκ hV hb hψ
    refine le_trans ?_ (add_le_add_left h3 B)
    rw [pairing_eq hs hV hF hψ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hr : 0 < c i - κ * ∑ j, c j := sub_pos.mpr (hκc i)
    simp only [reading_eq V _ (continuous_first i), ← smul_eq_mul (a := (c i - κ * ∑ j, c j)⁻¹),
      ← smul_eq_mul (a := c i - κ * ∑ j, c j), ← smul_eq_mul (a := (2 : ℝ)), ← map_smul, ← map_add]
    refine totalL_mono V fun σ => ?_
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      evC_apply, ev_mul, smul_eq_mul]
    have hf : 0 ≤ hiddenC a (first A c i) (continuous_first i) σ :=
      first_nonneg hA (fun i => (hc i).le) i _
    generalize hiddenC a (first A c i) (continuous_first i) σ = f at hf ⊢
    generalize c i - κ * ∑ j, c j = r at hr ⊢
    generalize ev (grad ψ i k) σ = u
    generalize ev (pderiv (i, k) F) σ = v
    have h6 : 2 * (u * v) ≤ r * (u * u) + r⁻¹ * (v * v) := by
      have h7 : 0 ≤ r⁻¹ * (r * u - v) ^ 2 := by positivity
      have h8 : r⁻¹ * (r * u - v) ^ 2 = r * (u * u) + r⁻¹ * (v * v) - 2 * (u * v) := by
        field_simp
        ring
      linarith only [h7, h8]
    have h9 := mul_le_mul_of_nonneg_right h6 hf
    linarith only [h9]
  have h3 : totalL V ((evC F - R) ^ 2 * massC a A) = totalL V (evC F ^ 2 * massC a A) -
      2 * totalL V (evC F * R * massC a A) + totalL V (massC a A * R ^ 2) := by
    have h4 : (evC F - R) ^ 2 * massC a A = evC F ^ 2 * massC a A -
        (2 : ℝ) • (evC F * R * massC a A) + massC a A * R ^ 2 := by
      rw [two_smul]
      ring
    rw [h4, map_add, map_sub, map_smul, smul_eq_mul]
  linarith only [h1, h2, h3]

/-- The variance bound for polynomials. -/
theorem covariance_poly (hab : a ≠ b) (M : Table A c) (hA : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j = A j i) (hc : ∀ i, 0 < c i) (hκ : 0 ≤ κ)
    (hκc : ∀ i, κ * ∑ j, c j < c i) (hV : V ∈ visible I a a) (hb : Curved a A V κ)
    (hF : F ∈ visible I a a) :
    covariance (ev (hiddenPoly a A + V)) (ev F) (ev F) ≤
      ∑ i, (c i - κ * ∑ j, c j)⁻¹ * ∑ k ∈ outside a a, mean (ev (hiddenPoly a A + V))
        (fun σ => (σ i).val a * load c (hidden a σ) * ev (pderiv (i, k) F) σ ^ 2) := by
  let S : Poly I N := hiddenPoly a A + V
  have hSc := continuous_ev S
  have hZ := LeeYang.partition_pos hSc
  let m := mean (ev S) (ev F)
  let G : Poly I N := F - C m
  have hG : G ∈ visible I a a := sub_mem hF ((visible I a a).algebraMap_mem _)
  have hGe (σ : I → Spin N) : ev G σ = ev F σ - m := by rw [ev_sub, ev_C]
  have h0 : totalL V (evC G * massC a A) = 0 := by
    rw [← integral_blind hV (G := evC G) (blind_ev hG)]
    have h1 : mean (ev S) (ev G) = 0 := by
      rw [show ev G = fun σ => ev F σ - m from funext hGe, mean_sub _ (continuous_ev F)
        continuous_const hSc, mean_const hSc, sub_self]
    rw [mean, div_eq_zero_iff] at h1
    exact h1.resolve_right hZ.ne'
  have h1 := centred_le hab M hA hs hc hκ hκc hV hb hG h0
  have h2 : covariance (ev S) (ev F) (ev F) = totalL V (evC G ^ 2 * massC a A) /
      LeeYang.partition (ev S) := by
    have h3 : Blind a (evC G ^ 2 : C(I → Spin N, ℝ)) := fun ε σ =>
      congrArg (· ^ 2) (blind_ev hG ε σ)
    rw [← integral_blind hV h3]
    change _ = mean (ev S) (fun σ => ev G σ ^ 2)
    have h4 : (fun σ => ev G σ ^ 2) = fun σ : I → Spin N => ev F σ * ev F σ -
        (2 * m * ev F σ - m ^ 2) := funext fun σ => by
      rw [hGe]
      ring
    have c1 : Continuous fun σ : I → Spin N => ev F σ * ev F σ :=
      (continuous_ev F).mul (continuous_ev F)
    have c2 : Continuous fun σ : I → Spin N => 2 * m * ev F σ :=
      continuous_const.mul (continuous_ev F)
    have c3 : Continuous fun σ : I → Spin N => 2 * m * ev F σ - m ^ 2 := c2.sub continuous_const
    rw [h4, mean_sub _ c1 c3 hSc, mean_sub _ c2 continuous_const hSc,
      mean_const_mul, mean_const hSc, covariance]
    change _ - m * m = _
    change _ = _ - (2 * m * m - m ^ 2)
    ring
  have h3 (i : I) (k : Fin N) : pderiv (i, k) G = pderiv (i, k) F := by
    rw [map_sub, pderiv_C, sub_zero]
  have h4 (i : I) (k : Fin N) : mean (ev S) (fun σ => (σ i).val a * load c (hidden a σ) *
      ev (pderiv (i, k) F) σ ^ 2) = reading a V (first A c i) (pderiv (i, k) F * pderiv (i, k) F) /
        LeeYang.partition (ev S) := by
    rw [← integral_action hV i (mul_mem (visible_pderiv hF _) (visible_pderiv hF _)), mean]
    refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun σ => ?_))
    simp only [ev_mul, ev_X, ev_loadPoly]
    ring
  change covariance (ev S) (ev F) (ev F) ≤ _
  rw [h2, div_le_iff₀ hZ]
  simp only [h3] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [h4, div_mul_cancel₀ _ hZ.ne']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
