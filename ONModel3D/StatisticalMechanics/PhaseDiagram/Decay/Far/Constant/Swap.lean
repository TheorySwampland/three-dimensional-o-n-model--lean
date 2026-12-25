module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Result

/-! Under two far legs the sine of the double label may be replaced by the sine of its
smoothed square, arrival/project.md (3), (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset Filter MeasureTheory
open Duration (Window window continuous_window)
open Ratio (wave)
open Ratio.Far (seed)
open Tensor (point)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The double label of the inner scale `a` in the unit `u`. -/
def hard (i j : Fin N) (a : ℕ) (u : ℝ) : SpinConfiguration N → ℝ :=
  twin i j (box (2 ^ a)) fun x => seed (2 ^ a) x / u

theorem gap_re (a w : ℕ) (u : ℝ) (σ : SpinConfiguration N) :
    (gap2 i j a w u σ).re = hard i j a u σ - soft i j a w σ := by
  rw [gap2, hard, twin, soft, mild, Complex.re_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.div_ofReal_re]
  ring

theorem continuous_hard (a : ℕ) (u : ℝ) : Continuous (hard (N := N) i j a u) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (Complex.continuous_re.comp
    ((Growth.continuous_site i j x).pow 2))

theorem continuous_soft (a w : ℕ) : Continuous (soft (N := N) i j a w) := continuous_mild _ _ _

theorem hard_local (a : ℕ) (u : ℝ) {σ τ : SpinConfiguration N}
    (h : Set.EqOn σ τ (box (2 ^ (a + 1)) : Set Site)) : hard i j a u σ = hard i j a u τ := by
  refine sum_congr rfl fun x hx => ?_
  rw [h (Ratio.box_mono (Nat.pow_le_pow_right two_pos (Nat.le_succ a)) hx)]

theorem soft_local (a w : ℕ) {σ τ : SpinConfiguration N}
    (h : Set.EqOn σ τ (box (2 ^ (a + 1)) : Set Site)) : soft i j a w σ = soft i j a w τ := by
  refine sum_congr rfl fun x hx => ?_
  rw [Ratio.window_local (leaf a w x) (A := (box (2 ^ (a + 1)) : Set Site))
    (by exact_mod_cast (leaf_source hx).support) h]

theorem quad_scale (B : Finset Site) (c : Site → Site → ℝ) (r : ℝ) (u v : SpinSpace N)
    (σ : SpinConfiguration N) : quad B (fun x y => r * c x y) u v σ = r * quad B c u v σ := by
  simp only [quad, mul_sum, mul_assoc]

theorem half_outside {s : Bool} {a n : ℕ} (hn : a + 5 ≤ n) {x : Site} (hx : x ∈ (half s n).support) :
    x ∉ box (2 ^ (a + 1)) := fun hb => by
  have h1 := (half_shell (s := s) (n := n) (by omega) (Finsupp.mem_support_iff.mp hx)).1
  have h2 := norm_point_le (R := 2 ^ n) (by positivity) hb
  have h3 : 2 * ((2 ^ (a + 1) : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ 1 / 4 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have : (2:ℝ) ^ (a + 5) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    rw [pow_succ] at *
    rw [pow_add] at this
    linarith [(by positivity : (0:ℝ) < 2 ^ a)]
  linarith

theorem exchange (hN : 3 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ M a₀ : ℕ, ∀ a ≥ a₀,
      ∀ n ≥ a + M, ∀ (w : ℕ) (u δ t : ℝ), 0 < δ → 0 < t →
        ∫ σ, ‖gap2 i j a w u σ‖ ^ 2 ∂ν.toMeasure ≤ δ / 4 ^ a → ∀ s s' : Bool,
          |∫ σ, (Real.sin (t * 2 ^ a * hard i j a u σ) - Real.sin (t * 2 ^ a * soft i j a w σ)) *
            far i j (half s n) (half s' n) σ ∂ν.toMeasure| ≤ C * 2 ^ a * (t * √δ + ε) := by
  have hN2 : 2 ≤ N.val := by omega
  obtain ⟨D, hD, hdom⟩ := domination hN h hij
  obtain ⟨Λ, hΛ, hp⟩ := prediction_all hN2 h hq
  obtain ⟨K, hK, hf⟩ := predict_fourth hN2 h
  refine ⟨2 * D * (32 * Λ ^ 2 * K + 8), by positivity, fun ε hε => ?_⟩
  obtain ⟨M, m₀, hM⟩ := hp ε hε
  refine ⟨M + 5, m₀, fun a ha n hn w u δ t hδ ht hgap s s' => ?_⟩
  set r := t * 2 ^ a with hr
  have hr0 : 0 < r := by positivity
  let c (x y : Site) : ℝ := r / 2 * gapKernel a w u x y
  let g (σ : SpinConfiguration N) : ℝ :=
    (Real.sin (r * hard i j a u σ) - Real.sin (r * soft i j a w σ)) / 2
  have hg : Continuous g := ((Real.continuous_sin.comp (continuous_const.mul (continuous_hard a u))).sub
    (Real.continuous_sin.comp (continuous_const.mul (continuous_soft a w)))).div_const 2
  have key (s : Bool) (e f : SpinSpace N) (k : Fin N) (he : ‖e‖ = 1) (hf' : ‖f‖ = 1)
      (hef : ⟪e, f⟫_ℝ = 0) :
      Integrable (fun σ => min 1 |quad (box (2 ^ (a + 1))) c e f σ| *
        predict ν (2 ^ (a + 1)) (half s n) k σ ^ 2) ν.toMeasure ∧
      ∫ σ, min 1 |quad (box (2 ^ (a + 1))) c e f σ| * predict ν (2 ^ (a + 1)) (half s n) k σ ^ 2
        ∂ν.toMeasure ≤ 2 * Λ ^ 2 * (t * √δ / 4 * (K * 2 ^ (a + 1 + 4))) + 2 * (ε * 2 ^ (a + 1)) := by
    obtain ⟨l, hl, hb⟩ := hM (a + 1) (by omega) n (by omega) s k
    refine weight_predict (continuous_quad _ c e f) hl (by positivity) (by positivity) ?_
      (hf (2 ^ (a + 1)) (a + 1 + 4) k) hb
    have h1 := gap_square (Growth.reflected h).2.1 hij a w u he hf' hef
    simp only [c, quad_scale, mul_pow]
    rw [integral_const_mul]
    have h2 : (r / 2) ^ 2 * (δ / 4 ^ a / 4) = (t * √δ / 4) ^ 2 := by
      rw [hr, div_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hδ.le, ← pow_mul, mul_comm a 2, pow_mul]
      norm_num; field_simp; norm_num
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h1 := hdom (2 ^ (a + 1)) c g (half s n) (half s' n)
    (2 * (2 * Λ ^ 2 * (t * √δ / 4 * (K * 2 ^ (a + 1 + 4))) + 2 * (ε * 2 ^ (a + 1))))
    (fun x y => by simp only [c]; rw [gapKernel_symm]) hg
    (fun σ τ he => by simp only [g]; rw [hard_local a u he, soft_local a w he])
    (half_nonneg s n) (half_nonneg s' n) (fun x hx => half_outside (by omega) hx)
    (fun x hx => half_outside (by omega) hx)
    (fun σ => by
      refine le_min ?_ ?_
      · simp only [g]
        rw [abs_div, abs_two, div_le_one two_pos]
        have a1 := Real.abs_sin_le_one (r * hard i j a u σ)
        have a2 := Real.abs_sin_le_one (r * soft i j a w σ)
        exact (abs_sub _ _).trans (by linarith)
      · simp only [c, quad_scale]
        rw [← mul_sub, ← (gap_parts (i := i) (j := j) a w u σ).1, gap_re, abs_mul,
          abs_of_pos (by positivity : 0 < r / 2)]
        simp only [g]
        rw [abs_div, abs_two]
        have a1 := Real.abs_sin_sub_sin_le (r * hard i j a u σ) (r * soft i j a w σ)
        rw [← mul_sub, abs_mul, abs_of_pos hr0] at a1
        linarith)
    (fun e f k he hf' hef => by
      obtain ⟨i1, b1⟩ := key s e f k he hf' hef
      obtain ⟨i2, b2⟩ := key s' e f k he hf' hef
      simp only [mul_add]
      rw [integral_add i1 i2]
      linarith)
  have h2 : ∫ σ, (Real.sin (r * hard i j a u σ) - Real.sin (r * soft i j a w σ)) *
      far i j (half s n) (half s' n) σ ∂ν.toMeasure =
        2 * ∫ σ, g σ * far i j (half s n) (half s' n) σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [g]; ring
  rw [h2, abs_mul, abs_two]
  refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans ?_
  have hs : 0 ≤ √δ := Real.sqrt_nonneg δ
  have e1 : (2:ℝ) ^ (a + 1 + 4) = 32 * 2 ^ a := by rw [pow_add, pow_add]; norm_num; ring
  have e2 : (2:ℝ) ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  rw [e1, e2]
  have p : (0:ℝ) < 2 ^ a := by positivity
  have q1 : 0 ≤ D * 2 ^ a * (t * √δ) := by positivity
  have q2 : 0 ≤ D * 2 ^ a * ε * (Λ ^ 2 * K) := by positivity
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
