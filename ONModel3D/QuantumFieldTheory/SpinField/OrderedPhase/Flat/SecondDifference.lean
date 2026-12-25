module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Domination
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import NonzeroQFT.Magnetization

/-! Second order decay of the sampled transforms, needed for the flat limits
of large-charge/exponent.md because their densities do not decay. Two
translations by one site give the square of the lattice chord, and the second
difference of a compact smooth window is quadratic in the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter QFTInfra.Foundation Critical Spectral Real
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint summable_norm_latticePoint)
open scoped Topology

theorem chord_sq_lower {t : ℝ} (ht : |t| ≤ π) :
    4 / π ^ 2 * t ^ 2 ≤ ‖1 - Complex.exp (↑t * Complex.I)‖ ^ 2 := by
  have hc := Real.cos_le_one_sub_mul_cos_sq ht
  have hs := Real.sin_sq_add_cos_sq t
  have he : 4 / π ^ 2 * t ^ 2 = 2 * (2 / π ^ 2 * t ^ 2) := by ring
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, he]
  linarith

theorem sampledTransform_shift (a : Spacing) (f : RealTest) (q : Point 2) (i : Fin 3) :
    sampledTransform a (f.compSubConstCLM ℝ (Pi.single i a.val)) q =
      Complex.exp (↑(a.val * q i) * Complex.I) * sampledTransform a f q := by
  let e : Site ≃ Site := Equiv.addRight (Pi.single i 1)
  rw [sampledTransform, sampledTransform, ← tsum_mul_left, ← e.tsum_eq]
  refine tsum_congr fun z => ?_
  have hl : latticePoint a.val (z + Pi.single i 1) - Pi.single i a.val = latticePoint a.val z := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [latticePoint]
      ring
    · simp [latticePoint, hj]
  simp only [e, Equiv.coe_addRight]
  rw [planeWave_step, SchwartzMap.compSubConstCLM_apply, hl, mul_smul_comm, mul_assoc]

/-- The supremum of the second derivative. -/
def curvature (f : RealTest) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0
    (SchwartzMap.fderivCLM ℝ (Point 2) (Point 2 →L[ℝ] ℝ) (SchwartzMap.fderivCLM ℝ (Point 2) ℝ f))

theorem curvature_nonneg (f : RealTest) : 0 ≤ curvature f := apply_nonneg _ _

theorem second_difference_le (f : RealTest) (h x : Point 2) :
    |f x - 2 * f (x - h) + f (x - h - h)| ≤ curvature f * ‖h‖ ^ 2 := by
  let F := SchwartzMap.fderivCLM ℝ (Point 2) ℝ f
  have hF (y : Point 2) : ‖F y - F (y - h)‖ ≤ curvature f * ‖h‖ := by
    have hm := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
      (C := curvature f) (fun z _ => F.differentiableAt)
      (fun z _ => SchwartzMap.norm_le_seminorm ℝ
        (SchwartzMap.fderivCLM ℝ (Point 2) (Point 2 →L[ℝ] ℝ) F) z)
      (Set.mem_univ (y - h)) (Set.mem_univ y)
    rwa [sub_sub_cancel] at hm
  have hd (y : Point 2) : DifferentiableAt ℝ (fun y => f (y - h)) y :=
    f.differentiableAt.comp y (differentiableAt_id.sub_const h)
  have hm := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun y => f y - f (y - h)) (C := curvature f * ‖h‖)
    (fun y _ => f.differentiableAt.sub (hd y))
    (fun y _ => by
      rw [fderiv_fun_sub f.differentiableAt (hd y), fderiv_comp_sub]
      exact hF y)
    (Set.mem_univ (x - h)) (Set.mem_univ x)
  rw [sub_sub_cancel, Real.norm_eq_abs] at hm
  refine (le_of_eq (congrArg _ ?_)).trans (hm.trans_eq ?_) <;> ring

theorem exists_window_plateau (r : ℝ) : ∃ χ : RealTest, HasCompactSupport (⇑χ) ∧
    (∀ x, 0 ≤ χ x) ∧ ∀ x, ‖x‖ ≤ r → χ x = 1 := by
  let b : ContDiffBump (0 : Point 2) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, b.hasCompactSupport,
    fun x => b.nonneg' x, fun x hx => b.one_of_mem_closedBall ?_⟩
  rw [mem_closedBall_zero_iff]
  exact hx.trans ((le_abs_self r).trans (le_add_of_nonneg_right zero_le_one))

theorem exists_second_difference_bound (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    ∃ χ : RealTest, HasCompactSupport (⇑χ) ∧ (∀ x, 0 ≤ χ x) ∧ ∀ h x : Point 2, ‖h‖ ≤ 1 →
      |f x - 2 * f (x - h) + f (x - h - h)| ≤ curvature f * ‖h‖ ^ 2 * χ x := by
  obtain ⟨M, _, hM⟩ := hf.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨χ, hχ, hp, h1⟩ := exists_window_plateau (M + 2)
  refine ⟨χ, hχ, hp, fun h x hh => ?_⟩
  by_cases hx : ‖x‖ ≤ M + 2
  · rw [h1 x hx, mul_one]
    exact second_difference_le f h x
  · have hz (y : Point 2) (hy : ‖x‖ - 2 ≤ ‖y‖) : f y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hs => hx (by linarith [hM y hs])
    have h2 := norm_sub_norm_le x h
    have h3 := norm_sub_norm_le (x - h) h
    rw [hz x (by linarith), hz (x - h) (by linarith), hz (x - h - h) (by linarith)]
    simpa using mul_nonneg (mul_nonneg (curvature_nonneg f) (sq_nonneg ‖h‖)) (hp x)

theorem sampledTransform_le_second (a : Spacing) (f χ : RealTest) (q : Point 2) (i : Fin 3)
    (hq : a.val • q ∈ frequencyCell) {K : ℝ} (hχ : ∀ x, 0 ≤ χ x)
    (hb : ∀ x, |f x - 2 * f (x - Pi.single i a.val) +
      f (x - Pi.single i a.val - Pi.single i a.val)| ≤ K * χ x) :
    4 / π ^ 2 * (a.val * q i) ^ 2 * ‖sampledTransform a f q‖ ≤
      a.val ^ 3 * (K * ∑' z : Site, |χ (latticePoint a.val z)|) := by
  let w := Complex.exp (↑(a.val * q i) * Complex.I)
  let T := SchwartzMap.compSubConstCLM (F := ℝ) ℝ (Pi.single i a.val : Point 2)
  have ht : |a.val * q i| ≤ π := abs_le.mpr (hq i (Set.mem_univ i))
  refine (mul_le_mul_of_nonneg_right (chord_sq_lower ht) (norm_nonneg _)).trans ?_
  have hs (u : RealTest) : HasSum (fun z : Site => a.val ^ 3 •
      (planeWave q (latticePoint a.val z) * (u (latticePoint a.val z) : ℂ)))
      (sampledTransform a u q) := tendsto_finiteTransform a u q
  have hc : Summable (fun z : Site => |χ (latticePoint a.val z)|) := by
    simpa only [Real.norm_eq_abs] using summable_norm_latticePoint a.property χ
  have he : ‖1 - w‖ ^ 2 * ‖sampledTransform a f q‖ = ‖sampledTransform a f q -
      (sampledTransform a (T f) q + sampledTransform a (T f) q) +
        sampledTransform a (T (T f)) q‖ := by
    have h1 : sampledTransform a (T f) q = w * sampledTransform a f q :=
      sampledTransform_shift a f q i
    have h2 : sampledTransform a (T (T f)) q = w * sampledTransform a (T f) q :=
      sampledTransform_shift a (T f) q i
    rw [h2, h1, ← norm_pow, ← norm_mul]
    congr 1
    ring
  rw [he]
  refine (((hs f).sub ((hs (T f)).add (hs (T f)))).add (hs (T (T f)))).norm_le_of_bounded
    ((hc.hasSum.mul_left K).mul_left (a.val ^ 3)) fun z => ?_
  have hz := hb (latticePoint a.val z)
  have hr : a.val ^ 3 • (planeWave q (latticePoint a.val z) * (f (latticePoint a.val z) : ℂ)) -
      (a.val ^ 3 • (planeWave q (latticePoint a.val z) * (T f (latticePoint a.val z) : ℂ)) +
        a.val ^ 3 • (planeWave q (latticePoint a.val z) * (T f (latticePoint a.val z) : ℂ))) +
      a.val ^ 3 • (planeWave q (latticePoint a.val z) * (T (T f) (latticePoint a.val z) : ℂ)) =
      a.val ^ 3 • (planeWave q (latticePoint a.val z) *
        ((f (latticePoint a.val z) - 2 * f (latticePoint a.val z - Pi.single i a.val) +
          f (latticePoint a.val z - Pi.single i a.val - Pi.single i a.val) : ℝ) : ℂ)) := by
    simp only [T, SchwartzMap.compSubConstCLM_apply, Complex.real_smul]
    push_cast
    ring
  rw [hr, norm_smul, Real.norm_of_nonneg (pow_nonneg a.property.le _), norm_mul, norm_planeWave,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ _)]
  exact mul_le_mul_of_nonneg_left hz (pow_nonneg a.property.le _)

theorem exists_sampledTransform_decay_sq (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Spacing, a.val ≤ 1 → ∀ q : Point 2, a.val • q ∈ frequencyCell →
      ‖sampledTransform a f q‖ ≤ C / (1 + ‖q‖) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := exists_sampledTransform_decay f hf
  obtain ⟨χ, hχ, hp, hb⟩ := exists_second_difference_bound f hf
  obtain ⟨D, hD, H⟩ := exists_difference_bound χ hχ
  have hk := curvature_nonneg f
  refine ⟨2 * (C + π ^ 2 / 4 * (curvature f * D)), by positivity, fun a ha q hq => ?_⟩
  have ha0 : 0 < a.val := a.property
  have h0 : ‖sampledTransform a f q‖ ≤ C :=
    (hc a ha q hq).trans (div_le_self hC.le (le_add_of_nonneg_right (norm_nonneg q)))
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ‖q j‖
  have hm : |q i| = ‖q‖ := le_antisymm (norm_le_pi_norm q i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (q i))).mpr hi)
  have hn : ‖(Pi.single i a.val : Point 2)‖ = a.val := by
    rw [Pi.norm_single, Real.norm_of_nonneg ha0.le]
  have h2 := (sampledTransform_le_second a f χ q i hq hp
    fun x => hb _ x (hn.trans_le ha)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (H a ha).1 (mul_nonneg hk (sq_nonneg _))) (pow_nonneg ha0.le 3))
  rw [hn, mul_pow, ← sq_abs (q i), hm] at h2
  have h3 : ‖q‖ ^ 2 * ‖sampledTransform a f q‖ ≤ π ^ 2 / 4 * (curvature f * D) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4 / π ^ 2 * a.val ^ 2 by positivity)).mp
    refine (le_of_eq ?_).trans (h2.trans_eq ?_)
    · ring
    · field_simp
  rw [le_div_iff₀ (by positivity)]
  have h4 := mul_nonneg (sq_nonneg (1 - ‖q‖)) (norm_nonneg (sampledTransform a f q))
  nlinarith only [h0, h3, h4]

theorem exists_windowTransform_decay_sq (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    ∃ C : ℝ, 0 < C ∧ (∀ a : Spacing, a.val ≤ 1 → ∀ q : Point 2, a.val • q ∈ frequencyCell →
      ‖sampledTransform a f q‖ ≤ C / (1 + ‖q‖) ^ 2) ∧
      ∀ q : Point 2, ‖windowTransform f q‖ ≤ C / (1 + ‖q‖) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := exists_sampledTransform_decay_sq f hf
  refine ⟨C, hC, hc, fun q => ?_⟩
  obtain ⟨R, hR⟩ := exists_seq_tendsto (atTop : Filter Scale)
  have ha : Tendsto (fun n => (spacing (R n)).val) atTop (𝓝 0) := vanishing_spacing hR
  have ht : Tendsto (fun n => ‖(spacing (R n)).val • q‖) atTop (𝓝 0) := by
    simpa only [zero_smul, norm_zero] using (ha.smul_const q).norm
  refine le_of_tendsto (tendsto_sampledTransform (vanishing_spacing hR) f q).norm ?_
  filter_upwards [ha.eventually (ge_mem_nhds one_pos), ht.eventually (ge_mem_nhds pi_pos)]
    with n hn hq
  exact hc _ hn q fun i _ => abs_le.mp ((norm_le_pi_norm _ i).trans hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
