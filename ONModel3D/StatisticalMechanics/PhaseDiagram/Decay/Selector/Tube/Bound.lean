module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Cutoff
import Mathlib.Tactic

/-! The trial function of a thin tube and its energy at given radii, plateau/tube.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Chain (source)
open scoped Topology

variable {S : ℝ → ℝ} {κ δ l r η d : ℝ} {x y z : Space}

/-- A square of the plane as a function. -/
def block (r : ℝ) : ℝ × ℝ → ℝ := (Icc (-r) r ×ˢ Icc (-r) r).indicator fun _ => 1

theorem integrable_block (r : ℝ) : Integrable (block r) :=
  (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
    (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)

theorem integral_block (hr : 0 ≤ r) : ∫ p, block r p = (2 * r) ^ 2 := by
  have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (Icc (-r) r) (Icc (-r) r)
  have h2 : ∫ _t in Icc (-r) r, (1:ℝ) = 2 * r := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [h2] at h1
  simp only [block]
  rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
  simp only [mul_one] at h1
  exact h1.trans (by ring)

/-- The trial function. -/
def trial (S : ℝ → ℝ) (δ l r η d : ℝ) (z y x : Space) : ℝ :=
  across S δ r (Real.log r - Real.log (3 * δ)) z x *
    along S η (z 2 - l / 2 - 2 * η) (z 2 + l / 2 + 2 * η) x * source (d / 4) (x - y)

/-- The points where the trial function lives. -/
theorem near_tube (hl : 0 < l) (hη : η ≤ l) (hrl : r ≤ l) (hr : 0 < r) (hdl : 10 * l ≤ d)
    (hy : d ≤ ‖y - z‖) (hw : width z x + δ ^ 2 < r ^ 2)
    (hx : x 2 ∈ Icc (z 2 - l / 2 - 2 * η) (z 2 + l / 2 + 2 * η)) :
    ‖x - z‖ ≤ 5 * l ∧ ‖y - z‖ - 5 * l ≤ ‖x - y‖ ∧ d / 2 ≤ ‖x - y‖ := by
  have h1 : ‖x - z‖ ≤ 5 * l := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    have h2 : (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 < r ^ 2 := by
      have : width z x = (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 := rfl
      nlinarith [sq_nonneg δ]
    have h3 : r ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hr.le hrl 2
    have h4 : (x 2 - z 2) ^ 2 ≤ (5 / 2 * l) ^ 2 :=
      sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
    nlinarith [sq_nonneg l]
  have h2 : ‖y - z‖ ≤ ‖x - y‖ + ‖x - z‖ := by
    rw [norm_sub_rev x y]
    exact norm_sub_le_norm_sub_add_norm_sub y x z
  exact ⟨h1, by linarith, by linarith⟩

theorem contDiff_trial (h : IsStep S κ) (hδ : 0 < δ) (hd : 0 < d) : ContDiff ℝ 2 (trial S δ l r η d z y) :=
  ((contDiff_across h hδ).mul (contDiff_along h)).mul
    ((Chain.contDiff_source (by positivity : 0 < d / 4)).comp (contDiff_id.sub contDiff_const))

/-- The pointwise bound of the gradient. -/
theorem gradient_le (h : IsStep S κ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ) (hl : 0 < l)
    (hr : 3 * δ < r) (hrl : r ≤ l) (hη : 0 < η) (hηl : η ≤ l) (hdl : 10 * l ≤ d)
    (hy : d ≤ ‖y - z‖) (x : Space) : ‖fderiv ℝ (trial S δ l r η d z y) x‖ ^ 2 ≤
      ((1 + κ) * ((‖y - z‖ - 5 * l)⁻¹ * ((1 + κ) / (Real.log r - Real.log (3 * δ)))) ^ 2 *
        ring (2 * δ) r (x 0 - z 0, x 1 - z 1) +
          (1 + κ⁻¹) * (4 * (‖y - z‖ - 5 * l)⁻¹ / η + 4 / d ^ 2) ^ 2 * block r (x 0 - z 0, x 1 - z 1)) *
        (Icc (z 2 - l / 2 - 2 * η) (z 2 + l / 2 + 2 * η)).indicator (fun _ => 1) (x 2) := by
  have hr0 : 0 < r := by linarith
  have hd : 0 < d := by linarith
  set Λ := Real.log r - Real.log (3 * δ) with hΛ
  have hΛ0 : 0 < Λ := sub_pos.mpr (Real.log_lt_log (by positivity) hr)
  set g := (‖y - z‖ - 5 * l)⁻¹
  have hg : 0 < g := inv_pos.mpr (by linarith)
  let A := across S δ r Λ z
  let B := along S η (z 2 - l / 2 - 2 * η) (z 2 + l / 2 + 2 * η)
  let G (x : Space) := source (d / 4) (x - y)
  have dA : HasFDerivAt A (fderiv ℝ A x) x :=
    ((contDiff_across h hδ).differentiable two_ne_zero x).hasFDerivAt
  have dB : HasFDerivAt B (fderiv ℝ B x) x := ((contDiff_along h).differentiable two_ne_zero x).hasFDerivAt
  have dG : HasFDerivAt G (fderiv ℝ G x) x :=
    (((Chain.contDiff_source (by positivity : 0 < d / 4)).comp
      (contDiff_id.sub contDiff_const)).differentiable two_ne_zero x).hasFDerivAt
  have hf : fderiv ℝ (trial S δ l r η d z y) x =
      (A x * B x) • fderiv ℝ G x + G x • (A x • fderiv ℝ B x + B x • fderiv ℝ A x) :=
    ((dA.mul dB).mul dG).fderiv
  have hA2 := norm_across_le (r := r) h hκ.le hδ hr0 hΛ0 hΛ z x
  have hA : 0 ≤ A x ∧ A x ≤ 1 := h.range (level δ r Λ z x)
  have hB : 0 ≤ B x ∧ B x ≤ 1 := along_range h x
  have hring := ring_nonneg (2 * δ) r (x 0 - z 0, x 1 - z 1)
  have hblock : 0 ≤ block r (x 0 - z 0, x 1 - z 1) := indicator_nonneg (fun _ _ => zero_le_one) _
  have hpos : 0 ≤ (1 + κ) * (g * ((1 + κ) / Λ)) ^ 2 * ring (2 * δ) r (x 0 - z 0, x 1 - z 1) +
      (1 + κ⁻¹) * (4 * g / η + 4 / d ^ 2) ^ 2 * block r (x 0 - z 0, x 1 - z 1) := by positivity
  by_cases hx : x 2 ∈ Icc (z 2 - l / 2 - 2 * η) (z 2 + l / 2 + 2 * η)
  · rw [indicator_of_mem hx, mul_one]
    by_cases hw : width z x + δ ^ 2 < r ^ 2
    · obtain ⟨-, h1, h2⟩ := near_tube hl hηl hrl hr0 hdl hy hw hx
      obtain ⟨h3, h4⟩ := norm_source_le (y := y) hd h2
      have hn : 0 < ‖x - y‖ := by linarith
      have h5 : ‖x - y‖⁻¹ ≤ g := inv_anti₀ (by linarith) h1
      have h6 : (‖x - y‖⁻¹) ^ 2 ≤ 4 / d ^ 2 := by
        have h7 := inv_anti₀ (by positivity : 0 < d / 2) h2
        refine (pow_le_pow_left₀ (inv_pos.mpr hn).le h7 2).trans_eq ?_
        field_simp
        norm_num
      have h7 : block r (x 0 - z 0, x 1 - z 1) = 1 := by
        have h8 : (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 < r ^ 2 := by
          have : width z x = (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 := rfl
          nlinarith [sq_nonneg δ]
        refine indicator_of_mem (show (x 0 - z 0, x 1 - z 1) ∈ Icc (-r) r ×ˢ Icc (-r) r from
          ⟨?_, ?_⟩) _
        · exact abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 1 - z 1)]) hr0.le)
        · exact abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0 - z 0)]) hr0.le)
      have hBn := norm_along_le (a := z 2 - l / 2 - 2 * η) (b := z 2 + l / 2 + 2 * η) h hκ1 hη x
      have hG : |G x| ≤ g := by
        change |source (d / 4) (x - y)| ≤ g
        rw [h3, abs_of_pos (inv_pos.mpr hn)]
        exact h5
      have h8 : ‖fderiv ℝ (trial S δ l r η d z y) x‖ ≤
          g * ‖fderiv ℝ A x‖ + (4 * g / η + 4 / d ^ 2) := by
        rw [hf]
        have t1 : ‖(A x * B x) • fderiv ℝ G x‖ ≤ 4 / d ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.1 hB.1)]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            ((mul_le_of_le_one_right hA.1 hB.2).trans hA.2)).trans (h4.trans h6)
        have t2 : ‖A x • fderiv ℝ B x‖ ≤ 4 / η := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hA.2).trans hBn
        have t3 : ‖B x • fderiv ℝ A x‖ ≤ ‖fderiv ℝ A x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hB.2
        have t4 : ‖G x • (A x • fderiv ℝ B x + B x • fderiv ℝ A x)‖ ≤
            g * (4 / η + ‖fderiv ℝ A x‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hG ((norm_add_le _ _).trans (add_le_add t2 t3)) (norm_nonneg _) hg.le
        refine (norm_add_le _ _).trans ((add_le_add t1 t4).trans_eq ?_)
        ring
      refine (pow_le_pow_left₀ (norm_nonneg _) h8 2).trans ?_
      have h9 (X Y : ℝ) : (X + Y) ^ 2 ≤ (1 + κ) * X ^ 2 + (1 + κ⁻¹) * Y ^ 2 := by
        have h10 : (1 + κ) * X ^ 2 + (1 + κ⁻¹) * Y ^ 2 - (X + Y) ^ 2 = κ⁻¹ * (κ * X - Y) ^ 2 := by
          field_simp
          ring
        have h11 : 0 ≤ κ⁻¹ * (κ * X - Y) ^ 2 := by positivity
        linarith
      refine (h9 _ _).trans (add_le_add ?_ (by rw [h7, mul_one]))
      rw [mul_pow, mul_pow, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA2 (sq_nonneg g)) (by positivity)
    · have h1 : A x = 0 := across_out h hr0 hΛ0 (not_lt.mp hw)
      have h2 : fderiv ℝ A x = 0 := by
        have h3 : ring (2 * δ) r (x 0 - z 0, x 1 - z 1) = 0 ∨ ‖fderiv ℝ A x‖ = 0 := by
          right
          have h4 : fderiv ℝ A x = deriv S (level δ r Λ z x) • fderiv ℝ (level δ r Λ z) x :=
            ((h.hasDerivAt _).comp_hasFDerivAt x
              ((contDiff_level hδ).differentiable two_ne_zero x).hasFDerivAt).fderiv
          rw [h4, h.flat _ (.inl ?_), zero_smul, norm_zero]
          refine div_nonpos_of_nonpos_of_nonneg ?_ hΛ0.le
          have h5 := Real.log_le_log (by positivity) (not_lt.mp hw)
          rw [Real.log_pow] at h5
          push_cast at h5
          linarith
        rcases h3 with h3 | h3
        · rw [h3, mul_zero] at hA2
          exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hA2 (sq_nonneg _)))
        · exact norm_eq_zero.mp h3
      rw [hf, h1, h2]
      simpa using hpos
  · obtain ⟨h1, h2⟩ := along_out h hη hx
    have h3 : B x = 0 := h1
    have h4 : fderiv ℝ B x = 0 := h2
    rw [hf, h3, h4, indicator_of_notMem hx]
    simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial
end
