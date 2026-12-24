module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Double
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Relative
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Remainder
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic.Ring

/-! The product of two transverse pairs at the same two sites is at most the
square of one pair, phase-diagram/infinite.md, (2). The field is along a
third coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram Filter
open LayerBridge.Capacity (exchange)
open scoped Topology ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {p q c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

theorem visible_projection (hpq : p ≠ q) (hcp : c ≠ p) (hcq : c ≠ q) (h : I → ℝ) :
    Visible hpq (projection (N := N) h c) := fun σ x =>
  Finset.sum_congr rfl fun i _ => by rw [place_other hpq σ x i c hcp hcq]

theorem energy_outside (p : Fin N) (h : I → ℝ) (σ : I → Spin N) :
    energy p u v J 0 (projection h c) σ = exchange u v J σ + projection h c σ := by
  simp [energy, projection]

theorem norm_anticharge_le (hpq : p ≠ q) (s : Spin N) : ‖anticharge p q s‖ ≤ 1 := by
  have h : ‖anticharge p q s‖^2 = radius p q s ^ 2 := by
    rw [radius_sq hpq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [anticharge, sq]
  have hr := radius_le_one (a := p) (b := q) s
  have h0 := radius_nonneg (a := p) (b := q) s
  nlinarith only [h, hr, h0, norm_nonneg (anticharge p q s)]

section

variable (hpq : p ≠ q) (hcp : c ≠ p) (hcq : c ≠ q)
include hpq hcp hcq

/-- Readings with `m` charges at `i` and `n < m` opposite charges at `k` vanish. -/
theorem integral_unbalanced (i k : I) {m n : ℕ} (hn : n < m) :
    (∫ σ : I → Spin N, anticharge p q (σ i) ^ m * conj (anticharge p q (σ k)) ^ n *
      (Real.exp (energy p u v J 0 (projection h c) σ) : ℂ) ∂prior I N) = 0 := by
  have hw (l : I) : Continuous (fun σ : I → Spin N => anticharge p q (σ l)) :=
    (continuous_anticharge p q).comp (continuous_apply l)
  refine integral_charged_pow hpq (visible_projection hpq hcp hcq h) (continuous_projection h c)
    (((hw i).pow m).mul ((Complex.continuous_conj.comp (hw k)).pow n))
    (Nat.sub_ne_zero_of_lt hn) fun e σ x => ?_
  have he : conj ((e⁻¹ : Circle) : ℂ) * ((e⁻¹ : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, inv_inv, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  simp only [anticharge_common, map_mul, mul_pow]
  have hm : ((e⁻¹ : Circle) : ℂ)^m = ((e⁻¹ : Circle) : ℂ)^(m-n) * ((e⁻¹ : Circle) : ℂ)^n := by
    rw [← pow_add, Nat.sub_add_cancel hn.le]
  have hu : ((e⁻¹ : Circle) : ℂ)^n * conj ((e⁻¹ : Circle) : ℂ)^n = 1 := by
    rw [← mul_pow, mul_comm, he, one_pow]
  rw [hm]
  linear_combination ((e⁻¹ : Circle) : ℂ)^(m-n) * anticharge p q (place hpq σ x i)^m *
    conj (anticharge p q (place hpq σ x k))^n * hu

/-- Two equal charges at both sites also vanish. -/
theorem integral_equal (i k : I) {m : ℕ} (hm : m ≠ 0) :
    (∫ σ : I → Spin N, anticharge p q (σ i) ^ m * anticharge p q (σ k) ^ m *
      (Real.exp (energy p u v J 0 (projection h c) σ) : ℂ) ∂prior I N) = 0 := by
  have hw (l : I) : Continuous (fun σ : I → Spin N => anticharge p q (σ l)) :=
    (continuous_anticharge p q).comp (continuous_apply l)
  refine integral_charged_pow hpq (visible_projection hpq hcp hcq h) (continuous_projection h c)
    (((hw i).pow m).mul ((hw k).pow m)) (n := 2*m) (by omega) fun e σ x => ?_
  simp only [anticharge_common, mul_pow]
  rw [two_mul, pow_add]
  ring

/-- The limit of the inequality for equal charges in a weak source. -/
theorem balanced_le (hJ : ∀ e, 0 ≤ J e) (h : I → ℝ) (i k : I) :
    let W (σ : I → Spin N) : ℂ := (Real.exp (energy p u v J 0 (projection h c) σ) : ℂ)
    (((2:ℂ)⁻¹ * ∫ σ, anticharge p q (σ i)^2 * conj (anticharge p q (σ k))^2 * W σ ∂prior I N) *
        ∫ σ, W σ ∂prior I N).re ≤
      ((∫ σ, anticharge p q (σ i) * conj (anticharge p q (σ k)) * W σ ∂prior I N)^2).re := by
  intro W
  let w (σ : I → Spin N) := anticharge p q (σ i)
  let y (σ : I → Spin N) := conj (anticharge p q (σ k))
  have hw : Continuous w := (continuous_anticharge p q).comp (continuous_apply i)
  have hy : Continuous y := Complex.continuous_conj.comp
    ((continuous_anticharge p q).comp (continuous_apply k))
  have hW : Continuous W := Complex.continuous_ofReal.comp
    (continuous_energy (continuous_projection h c)).rexp
  have hn (σ : I → Spin N) : ‖y σ‖ ≤ 1 := by
    rw [show ‖y σ‖ = ‖anticharge p q (σ k)‖ from RCLike.norm_conj _]
    exact norm_anticharge_le hpq _
  have h2 := tendsto_leading (μ := prior I N) (G := fun σ => w σ^2 * W σ) ((hw.pow 2).mul hW)
    hy hn 2 (fun m hm => by
      simpa only [mul_right_comm] using
        integral_unbalanced (u := u) (v := v) (J := J) (h := h) hpq hcp hcq i k hm)
  have h1 := tendsto_leading (μ := prior I N) (G := fun σ => w σ * W σ) (hw.mul hW)
    hy hn 1 (fun m hm => by
      simpa only [mul_right_comm, pow_one] using
        integral_unbalanced (u := u) (v := v) (J := J) (h := h) hpq hcp hcq i k hm)
  have h0 := tendsto_leading (μ := prior I N) (G := W) hW hy hn 0 (by simp)
  have hle := le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp (h2.mul h0))
    ((Complex.continuous_re.tendsto _).comp (h1.pow 2)) (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 < s := hs
      have hc := source_concave (u := u) (v := v) hJ hpq hcp hcq h i k hs0.le
      simp only [← energy_outside p h] at hc
      have ha (σ : I → Spin N) : anticharge p q (σ i) *
          (w σ * W σ * Complex.exp (s * y σ)) = w σ^2 * W σ * Complex.exp (s * y σ) := by ring
      have hb (σ : I → Spin N) : anticharge p q (σ i) *
          (W σ * Complex.exp (s * conj (anticharge p q (σ k)))) =
            w σ * W σ * Complex.exp (s * y σ) := by ring
      change ((∫ σ, anticharge p q (σ i) * (anticharge p q (σ i) *
        (W σ * Complex.exp (s * conj (anticharge p q (σ k))))) ∂prior I N) *
          ∫ σ, W σ * Complex.exp (s * y σ) ∂prior I N).re ≤
        ((∫ σ, anticharge p q (σ i) * (W σ * Complex.exp (s * conj (anticharge p q (σ k))))
          ∂prior I N) * ∫ σ, anticharge p q (σ i) *
            (W σ * Complex.exp (s * conj (anticharge p q (σ k)))) ∂prior I N).re at hc
      simp only [hb] at hc
      simp only [ha] at hc
      simp only [Function.comp_apply, pow_zero, div_one, pow_one]
      have hr (z : ℂ) : (z / (s:ℂ)^2).re = z.re / s^2 := by
        rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
      rw [div_mul_eq_mul_div, div_pow, hr, hr, sq (∫ σ, _ ∂prior I N)]
      exact div_le_div_of_nonneg_right hc (sq_nonneg s))
  have hf : ((Nat.factorial 2 : ℕ) : ℂ) = 2 := by norm_num
  simp only [hf, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_one,
    pow_zero, mul_one] at hle
  simpa only [mul_right_comm _ (W _)] using hle

/-- The upper bound for two transverse pairs. -/
theorem double_pair_le (hJ : ∀ e, 0 ≤ J e) (h : I → ℝ) (i k : I) :
    mean (fun σ : I → Spin N => exchange u v J σ + projection h c σ)
        (fun σ => (σ i).val p * (σ i).val q * ((σ k).val p * (σ k).val q)) ≤
      (mean (fun σ : I → Spin N => exchange u v J σ + projection h c σ)
        (fun σ => (σ i).val q * (σ k).val q))^2 := by
  let H (σ : I → Spin N) := energy p u v J 0 (projection h c) σ
  have hH : Continuous H := continuous_energy (continuous_projection h c)
  have hHe : (fun σ : I → Spin N => exchange u v J σ + projection h c σ) = H :=
    funext fun σ => (energy_outside p h σ).symm
  let W (σ : I → Spin N) : ℂ := (Real.exp (H σ) : ℂ)
  let A (σ : I → Spin N) := (σ i).val p * (σ i).val q * ((σ k).val p * (σ k).val q)
  let B (σ : I → Spin N) := (σ i).val q * (σ k).val q
  have hw (l : I) : Continuous (fun σ : I → Spin N => anticharge p q (σ l)) :=
    (continuous_anticharge p q).comp (continuous_apply l)
  have hy : Continuous (fun σ : I → Spin N => conj (anticharge p q (σ k))) :=
    Complex.continuous_conj.comp (hw k)
  have hW : Continuous W := Complex.continuous_ofReal.comp hH.rexp
  have hi {K : (I → Spin N) → ℂ} (hK : Continuous K) : Integrable K (prior I N) :=
    hK.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc := balanced_le (u := u) (v := v) hpq hcp hcq hJ h i k
  have hP : (∫ σ, W σ ∂prior I N) = (partition H : ℂ) := integral_complex_ofReal
  have hsub (K L : (I → Spin N) → ℂ) (hK : Continuous K) (hL : Continuous L)
      (h0 : (∫ σ, L σ ∂prior I N) = 0) (r : (I → Spin N) → ℝ) (hr : ∀ σ, (K σ - L σ).re = r σ) :
      (∫ σ, K σ ∂prior I N).re = ∫ σ, r σ ∂prior I N := by
    rw [← sub_zero (∫ σ, K σ ∂prior I N), ← h0, ← integral_sub (hi hK) (hi hL)]
    exact (integral_re (hi (hK.sub hL))).symm.trans (integral_congr_ae (ae_of_all _ hr))
  have h2 : (∫ σ, anticharge p q (σ i)^2 * conj (anticharge p q (σ k))^2 * W σ ∂prior I N).re =
      8 * ∫ σ, A σ * Real.exp (H σ) ∂prior I N := by
    rw [← integral_const_mul]
    refine hsub (fun σ => anticharge p q (σ i)^2 * conj (anticharge p q (σ k))^2 * W σ)
      (fun σ => anticharge p q (σ i)^2 * anticharge p q (σ k)^2 * W σ)
      ((((hw i).pow 2).mul (hy.pow 2)).mul hW) ((((hw i).pow 2).mul ((hw k).pow 2)).mul hW)
      (integral_equal (u := u) (v := v) (J := J) (h := h) hpq hcp hcq i k two_ne_zero) _
      fun σ => ?_
    dsimp only
    rw [← sub_mul, Complex.re_mul_ofReal]
    simp only [A, anticharge, sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h1 : (∫ σ, anticharge p q (σ i) * conj (anticharge p q (σ k)) * W σ ∂prior I N).re =
      2 * ∫ σ, B σ * Real.exp (H σ) ∂prior I N := by
    have h0 := integral_equal (u := u) (v := v) (J := J) (h := h) hpq hcp hcq i k one_ne_zero
    simp only [pow_one] at h0
    rw [← integral_const_mul]
    refine hsub (fun σ => anticharge p q (σ i) * conj (anticharge p q (σ k)) * W σ)
      (fun σ => anticharge p q (σ i) * anticharge p q (σ k) * W σ)
      (((hw i).mul hy).mul hW) (((hw i).mul (hw k)).mul hW) h0 _ fun σ => ?_
    dsimp only
    rw [← sub_mul, Complex.re_mul_ofReal]
    simp only [B, anticharge, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hp : 0 < partition H := LeeYang.partition_pos hH
  have hle : (∫ σ, A σ * Real.exp (H σ) ∂prior I N) * partition H ≤
      (∫ σ, B σ * Real.exp (H σ) ∂prior I N)^2 := by
    change (((2:ℂ)⁻¹ * ∫ σ, anticharge p q (σ i)^2 * conj (anticharge p q (σ k))^2 * W σ
      ∂prior I N) * ∫ σ, W σ ∂prior I N).re ≤
        ((∫ σ, anticharge p q (σ i) * conj (anticharge p q (σ k)) * W σ ∂prior I N)^2).re at hc
    rw [hP, Complex.re_mul_ofReal, show ((2:ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, h2, sq (∫ σ, _ ∂prior I N), Complex.mul_re, h1] at hc
    nlinarith only [hc, sq_nonneg (∫ σ, anticharge p q (σ i) * conj (anticharge p q (σ k)) * W σ
      ∂prior I N).im]
  rw [hHe, mean, mean, div_pow, div_le_div_iff₀ hp (pow_pos hp 2)]
  calc
    _ = ((∫ σ, A σ * Real.exp (H σ) ∂prior I N) * partition H) * partition H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle hp.le

end

/-- Conditional means of functions with nonnegative coefficients. -/
theorem bracket_quadrant_nonneg {a b : Fin N} (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (σ : I → Spin N) {F : C(I → Circle,ℝ)} (hF : F ∈ quadrant I) :
    0 ≤ bracket a b u v J h σ F := by
  let A := coupling a b u v J h σ
  have hA : ∀ k, 0 ≤ A k := coupling_nonneg u v hJ hh σ
  let S : C(I → Circle,ℝ) := (∑ e, ContinuousMap.const _ (A (.inl e)) *
    (cosine (u e) * cosine (v e) + sine (u e) * sine (v e))) +
      ∑ i, ContinuousMap.const _ (A (.inr i)) * cosine i
  have hS : S ∈ quadrant I :=
    add_mem (sum_mem fun _ _ => mul_mem (quadrant_const (hA _))
      (add_mem (mul_mem (quadrant_cosine _) (quadrant_cosine _))
        (mul_mem (quadrant_sine _) (quadrant_sine _))))
      (sum_mem fun _ _ => mul_mem (quadrant_const (hA _)) (quadrant_cosine _))
  refine div_nonneg ((quadrant_integral_nonneg (mul_mem hF (quadrant_exp hS))).trans_eq
    (integral_congr_ae (ae_of_all _ fun x => ?_))) (XY.partition_pos _ _ _).le
  change F x * Real.exp (S x) = F x * XY.angleWeight (charge u v) A 1 x
  refine congrArg _ (congrArg Real.exp ?_)
  simp only [S, ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
    ContinuousMap.const_apply, Fintype.sum_sum_type, charge_edge, charge_site, Pi.one_apply,
    mul_one, XY.real_div]
  rfl

theorem double_pair_nonneg (hpq : p ≠ q) (hcp : c ≠ p) (hcq : c ≠ q) (hJ : ∀ e, 0 ≤ J e)
    (h : I → ℝ) (i k : I) :
    0 ≤ mean (fun σ : I → Spin N => exchange u v J σ + projection h c σ)
      (fun σ => (σ i).val p * (σ i).val q * ((σ k).val p * (σ k).val q)) := by
  let A (σ : I → Spin N) := (σ i).val p * (σ i).val q * ((σ k).val p * (σ k).val q)
  have hv (l : I) (r : Fin N) : Continuous (fun σ : I → Spin N => (σ l).val r) := continuous_bias l r
  have hA : Continuous A := ((hv i p).mul (hv i q)).mul ((hv k p).mul (hv k q))
  rw [show (fun σ : I → Spin N => exchange u v J σ + projection h c σ) =
    energy p u v J 0 (projection h c) from funext fun σ => (energy_outside p h σ).symm,
    ← mean_bracket hpq (visible_projection hpq hcp hcq h) (continuous_projection h c) hA]
  refine div_nonneg (integral_nonneg fun σ => mul_nonneg ?_ (Real.exp_pos _).le)
    (LeeYang.partition_pos (continuous_energy (continuous_projection h c))).le
  let G : C(I → Circle,ℝ) :=
    ContinuousMap.const _ (radius p q (σ i) ^ 2 * radius p q (σ k) ^ 2) *
      (cosine i * sine i * (cosine k * sine k))
  have hG : G ∈ quadrant I := mul_mem (quadrant_const (by positivity))
    (mul_mem (mul_mem (quadrant_cosine i) (quadrant_sine i))
      (mul_mem (quadrant_cosine k) (quadrant_sine k)))
  refine (bracket_quadrant_nonneg hJ (h := 0) (fun _ => le_rfl) σ hG).trans_eq
    (congrArg _ (funext fun x => ?_))
  change radius p q (σ i) ^ 2 * radius p q (σ k) ^ 2 *
    (XY.re (x i) * XY.im (x i) * (XY.re (x k) * XY.im (x k))) = _
  simp only [A, place_first, place_second]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
