module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Share
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Split
import Mathlib.Tactic.LinearCombination

/-! Replace the coordinates of a vector in two orthogonal planes and keep the sum of
their squared lengths. Lebesgue measure does not change when the share of the
first plane and both phases are uniform, critical-state/work/moderate.md, section
seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open MeasureTheory Set
open QuantumFieldTheory.SpinField.Critical.Charge
open StatisticalMechanics.PhaseDiagram
open scoped ENNReal unitInterval

variable {N : ℕ+} {a b c d : Fin N}

/-- Four distinct axes, for the planes of `a`, `b` and of `c`, `d`. -/
structure Distinct (a b c d : Fin N) : Prop where
  ab : a ≠ b
  cd : c ≠ d
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d

/-- Replace the coordinates in the two planes. -/
def blend (a b c d : Fin N) (x : SpinSpace N) (z w : ℂ) : SpinSpace N :=
  assemble c d (transverse c d (assemble a b (transverse a b x) z)) w

theorem continuous_blend (h : Distinct a b c d) :
    Continuous fun p : SpinSpace N × ℂ × ℂ => blend a b c d p.1 p.2.1 p.2.2 :=
  (continuous_assemble h.cd).comp (((continuous_transverse c d).comp ((continuous_assemble h.ab).comp
    (((continuous_transverse a b).comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd))

section Coordinate

variable (h : Distinct a b c d) (x : SpinSpace N) (z w : ℂ)
include h

theorem blend_a : blend a b c d x z w a = z.re := by
  rw [blend, assemble_other _ _ _ _ _ h.ac h.ad]
  exact assemble_first a b _ z

theorem blend_b : blend a b c d x z w b = z.im := by
  rw [blend, assemble_other _ _ _ _ _ h.bc h.bd]
  exact assemble_second h.ab _ z

omit h in
theorem blend_c : blend a b c d x z w c = w.re := assemble_first c d _ w

theorem blend_d : blend a b c d x z w d = w.im := assemble_second h.cd _ w

omit h in
theorem blend_other {k : Fin N} (ha : k ≠ a) (hb : k ≠ b) (hc : k ≠ c) (hd : k ≠ d) :
    blend a b c d x z w k = x k := by
  rw [blend, assemble_other _ _ _ _ _ hc hd]
  exact assemble_other a b _ z k ha hb

theorem planar_blend_first : planar a b (blend a b c d x z w) = z := by
  rw [planar, blend_a h, blend_b h, mul_comm, Complex.re_add_im]

theorem planar_blend_second : planar c d (blend a b c d x z w) = w := planar_assemble h.cd _ w

theorem blend_blend (z' w' : ℂ) :
    blend a b c d (blend a b c d x z w) z' w' = blend a b c d x z' w' := by
  ext k
  by_cases ha : k = a
  · rw [ha, blend_a h, blend_a h]
  by_cases hb : k = b
  · rw [hb, blend_b h, blend_b h]
  by_cases hc : k = c
  · rw [hc, blend_c, blend_c]
  by_cases hd : k = d
  · rw [hd, blend_d h, blend_d h]
  rw [blend_other _ _ _ ha hb hc hd, blend_other _ _ _ ha hb hc hd, blend_other _ _ _ ha hb hc hd]

theorem norm_blend : ‖blend a b c d x z w‖ ^ 2 =
    ‖x‖ ^ 2 - (‖planar a b x‖ ^ 2 + ‖planar c d x‖ ^ 2) + (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 := planar_norm_sq h.cd (assemble a b (transverse a b x) z)
  have h2 : planar c d (assemble a b (transverse a b x) z) = planar c d x := by
    rw [planar, planar, assemble_other _ _ _ _ _ h.ac.symm h.bc.symm,
      assemble_other _ _ _ _ _ h.ad.symm h.bd.symm]
    rfl
  rw [h2, assemble_norm_sq h.ab] at h1
  have h3 := planar_norm_sq h.ab x
  rw [blend, assemble_norm_sq h.cd]
  linarith

theorem blend_smul (r : ℝ) :
    blend a b c d (r • x) (r * z) (r * w) = r • blend a b c d x z w := by
  ext k
  rw [PiLp.smul_apply, smul_eq_mul]
  by_cases ha : k = a
  · rw [ha, blend_a h, blend_a h, Complex.re_ofReal_mul]
  by_cases hb : k = b
  · rw [hb, blend_b h, blend_b h, Complex.im_ofReal_mul]
  by_cases hc : k = c
  · rw [hc, blend_c, blend_c, Complex.re_ofReal_mul]
  by_cases hd : k = d
  · rw [hd, blend_d h, blend_d h, Complex.im_ofReal_mul]
  rw [blend_other _ _ _ ha hb hc hd, blend_other _ _ _ ha hb hc hd, PiLp.smul_apply, smul_eq_mul]

end Coordinate

/-- The sum of the squared lengths in the two planes. -/
def total (a b c d : Fin N) (x : SpinSpace N) : ℝ := ‖planar a b x‖ ^ 2 + ‖planar c d x‖ ^ 2

theorem continuous_total : Continuous (total a b c d) := by
  unfold total planar
  fun_prop

/-- Choose the share `q.1` of the first plane and the two phases. -/
def deal (a b c d : Fin N) (x : SpinSpace N) (q : I × Circle × Circle) : SpinSpace N :=
  blend a b c d x (planePolar (q.2.1, total a b c d x * q.1.val))
    (planePolar (q.2.2, total a b c d x * (1 - q.1.val)))

theorem continuous_deal (h : Distinct a b c d) :
    Continuous fun p : SpinSpace N × I × Circle × Circle => deal a b c d p.1 p.2 := by
  have ht : Continuous fun p : SpinSpace N × I × Circle × Circle => total a b c d p.1 :=
    continuous_total.comp continuous_fst
  exact (continuous_blend h).comp (continuous_fst.prodMk
    ((continuous_planePolar.comp (by fun_prop)).prodMk (continuous_planePolar.comp (by fun_prop))))

theorem total_nonneg (x : SpinSpace N) : 0 ≤ total a b c d x := by unfold total; positivity

theorem norm_deal (h : Distinct a b c d) (x : SpinSpace N) (q : I × Circle × Circle) :
    ‖deal a b c d x q‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), deal, norm_blend h,
    norm_planePolar _ (mul_nonneg (total_nonneg x) q.1.property.1),
    norm_planePolar _ (mul_nonneg (total_nonneg x) (sub_nonneg.mpr q.1.property.2)), total]
  ring

theorem planePolar_scale (x : Circle) (p : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    planePolar (x, r ^ 2 * p) = r * planePolar (x,p) := by
  rw [planePolar, planePolar, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, Complex.ofReal_mul,
    mul_assoc]

theorem deal_smul (h : Distinct a b c d) (x : SpinSpace N) (q : I × Circle × Circle) {r : ℝ}
    (hr : 0 ≤ r) : deal a b c d (r • x) q = r • deal a b c d x q := by
  have hp (i j : Fin N) : ‖planar i j (r • x)‖ ^ 2 = r ^ 2 * ‖planar i j x‖ ^ 2 := by
    have : planar i j (r • x) = r * planar i j x := by
      simp only [planar, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [this, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have ht : total a b c d (r • x) = r ^ 2 * total a b c d x := by rw [total, hp, hp, total, mul_add]
  rw [deal, ht, mul_assoc, mul_assoc, planePolar_scale _ _ hr, planePolar_scale _ _ hr,
    blend_smul h, deal]

/-- The two planes as an inner integral. -/
theorem lintegral_two (h : Distinct a b c d) {G : SpinSpace N → ℝ≥0∞} (hG : Measurable G) :
    volume (Metric.ball (0:ℂ) 1) * ∫⁻ x, G x =
      ∫⁻ u, (Metric.ball (0:ℂ) 1).indicator 1 (planar c d (assemble a b u 0)) *
        ∫⁻ z, ∫⁻ w, G (blend a b c d (assemble a b u 0) z w) := by
  let K (t : Transverse c d) : ℝ≥0∞ := ∫⁻ w, G (assemble c d t w)
  let e : ℂ → ℝ≥0∞ := (Metric.ball (0:ℂ) 1).indicator 1
  have he : Measurable e := measurable_one.indicator Metric.isOpen_ball.measurableSet
  have hcd := (continuous_assemble h.cd).measurable
  have hab := (continuous_assemble h.ab).measurable
  have hK : Measurable K := Measurable.lintegral_prod_right' (hG.comp hcd)
  have hp : Measurable (planar c d) := by unfold planar; fun_prop
  have h1 : ∫⁻ x, G x = ∫⁻ t, K t := by
    rw [← (assemble_preserving h.cd).lintegral_comp hG, lintegral_prod (fun p : Transverse c d × ℂ => G (assemble c d p.1 p.2))
      (hG.comp hcd).aemeasurable]
  have h2 : volume (Metric.ball (0:ℂ) 1) * ∫⁻ t, K t =
      ∫⁻ x, K (transverse c d x) * e (planar c d x) := by
    have hq : Measurable fun x : SpinSpace N => K (transverse c d x) * e (planar c d x) :=
      (hK.comp (continuous_transverse c d).measurable).mul (he.comp hp)
    rw [← (assemble_preserving h.cd).lintegral_comp hq]
    simp only [transverse_assemble, planar_assemble h.cd]
    rw [lintegral_prod_mul hK.aemeasurable he.aemeasurable, mul_comm]
    refine congrArg (_ * ·) ?_
    rw [lintegral_indicator_one Metric.isOpen_ball.measurableSet]
  have hq : Measurable fun x : SpinSpace N => K (transverse c d x) * e (planar c d x) :=
    (hK.comp (continuous_transverse c d).measurable).mul (he.comp hp)
  rw [h1, h2, ← (assemble_preserving h.ab).lintegral_comp hq,
    lintegral_prod (fun p : Transverse a b × ℂ => K (transverse c d (assemble a b p.1 p.2)) *
      e (planar c d (assemble a b p.1 p.2))) (hq.comp hab).aemeasurable]
  refine lintegral_congr fun u => ?_
  have h3 (z : ℂ) : planar c d (assemble a b u z) = planar c d (assemble a b u 0) := by
    rw [planar, planar, assemble_other _ _ _ _ _ h.ac.symm h.bc.symm,
      assemble_other _ _ _ _ _ h.ad.symm h.bd.symm, assemble_other _ _ _ _ _ h.ac.symm h.bc.symm,
      assemble_other _ _ _ _ _ h.ad.symm h.bd.symm]
  simp only [h3]
  have h4 : Measurable fun z : ℂ => K (transverse c d (assemble a b u z)) :=
    hK.comp ((continuous_transverse c d).measurable.comp
      (hab.comp (measurable_const.prodMk measurable_id)))
  rw [lintegral_mul_const _ h4, mul_comm]
  simp only [K, blend, transverse_assemble]
  rfl

/-- The uniform law of the share and the two phases. -/
abbrev dealLaw : Measure (I × Circle × Circle) := volume.prod (XY.uniform.prod XY.uniform)

/-- The average over the share and the phases. -/
def average (a b c d : Fin N) (G : SpinSpace N → ℝ≥0∞) (x : SpinSpace N) : ℝ≥0∞ :=
  ∫⁻ q, G (deal a b c d x q) ∂dealLaw

theorem measurable_average (h : Distinct a b c d) {G : SpinSpace N → ℝ≥0∞} (hG : Measurable G) :
    Measurable (average a b c d G) :=
  Measurable.lintegral_prod_right' (f := fun p : SpinSpace N × I × Circle × Circle =>
    G (deal a b c d p.1 p.2)) (hG.comp (continuous_deal h).measurable)

theorem average_eq (h : Distinct a b c d) {G : SpinSpace N → ℝ≥0∞} (hG : Measurable G)
    (x : SpinSpace N) : average a b c d G x =
      ∫⁻ s : I, ∫⁻ y, ∫⁻ z, G (deal a b c d x (s,y,z)) ∂XY.uniform ∂XY.uniform := by
  have hc : Continuous fun q : I × Circle × Circle =>
      ((x,q) : SpinSpace N × I × Circle × Circle) := continuous_const.prodMk continuous_id
  have hm : Measurable fun q : I × Circle × Circle => G (deal a b c d x q) :=
    hG.comp ((continuous_deal h).comp hc).measurable
  rw [average, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun s => ?_
  exact lintegral_prod (fun q : Circle × Circle => G (deal a b c d x (s,q)))
    (hm.comp measurable_prodMk_left).aemeasurable

theorem lintegral_average (h : Distinct a b c d) {G : SpinSpace N → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, average a b c d G x = ∫⁻ x, G x := by
  have hb0 : volume (Metric.ball (0:ℂ) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hb1 : volume (Metric.ball (0:ℂ) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine (ENNReal.mul_right_inj hb0 hb1).mp ?_
  rw [lintegral_two h hG, lintegral_two h (measurable_average h hG)]
  refine lintegral_congr fun u => ?_
  set x := assemble a b u 0
  have hg : Measurable fun p : ℂ × ℂ => G (blend a b c d x p.1 p.2) :=
    hG.comp ((continuous_blend h).measurable.comp (measurable_const.prodMk measurable_id))
  have hs (z w : ℂ) : average a b c d G (blend a b c d x z w) =
      stir (fun p : ℂ × ℂ => G (blend a b c d x p.1 p.2)) (z,w) := by
    simp only [average_eq h hG, stir, deal, total, planar_blend_first h, planar_blend_second h,
      blend_blend h]
  simp only [hs, lintegral_stir hg]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
