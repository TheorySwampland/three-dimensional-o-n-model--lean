module

public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import NonzeroQFT.RegularityAnalytic

/-!
# Uniform derivative bounds from single complex coordinates

A function with a bounded holomorphic extension in each coordinate has a
joint extension. Its radius and its bound depend only on the number of
coordinates, so every derivative at the center has a uniform bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Chart

open Metric Filter Function
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each coordinate line through the real cube has a bounded extension to a disk. -/
def Sections (f : (ι → ℝ) → ℝ) (r B : ℝ) : Prop :=
  ∀ i (u : ι → ℝ), ‖u‖ ≤ r → ∃ G : ℂ → ℂ,
    DifferentiableOn ℂ G (ball 0 (2*r)) ∧ (∀ z ∈ ball 0 (2*r), ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, |t| ≤ r → G t = (f (update u i t) : ℂ)

/-- A linear change of variables costs a power of its norm. -/
theorem norm_comp_right {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : E →L[ℝ] F) {f : F → H} {s : Set F} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {x : E} (hx : A x ∈ s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ A) x‖ ≤ ‖iteratedFDeriv ℝ n f (A x)‖ * ‖A‖ ^ n := by
  have ho : IsOpen (A ⁻¹' s) := hs.preimage A.continuous
  have he := A.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ho.uniqueDiffOn hx
    (i := n) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen n ho hx, iteratedFDerivWithin_of_isOpen n hs hx] at he
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp

/-- Cauchy bounds for the real derivatives of a holomorphic function. -/
theorem norm_iterated {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (n : ℕ) : ∀ {ρ : ℝ}, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
        [IsScalarTower ℝ ℂ F] [CompleteSpace F] (H : E → F) (M : ℝ), 0 ≤ M →
        AnalyticOnNhd ℂ H (ball 0 ρ) → (∀ z ∈ ball 0 ρ, ‖H z‖ ≤ M) →
          ‖iteratedFDeriv ℝ n H 0‖ ≤ C * M := by
  induction n with
  | zero =>
    intro ρ hρ
    refine ⟨1, zero_le_one, fun F _ _ _ _ _ H M _ _ hb => ?_⟩
    rw [norm_iteratedFDeriv_zero, one_mul]
    exact hb 0 (mem_ball_self hρ)
  | succ n ih =>
    intro ρ hρ
    obtain ⟨C, hC, h⟩ := ih (half_pos hρ)
    refine ⟨C * (2 / (ρ/2)), by positivity, fun F _ _ _ _ _ H M hM hd hb => ?_⟩
    have hsub (z : E) (hz : z ∈ ball 0 (ρ/2)) : ball z (ρ/2) ⊆ ball 0 ρ := by
      apply ball_subset_ball'
      have := mem_ball.mp hz
      linarith
    have hd' : AnalyticOnNhd ℂ (fderiv ℂ H) (ball 0 (ρ/2)) :=
      hd.fderiv.mono (ball_subset_ball (half_le_self hρ.le))
    have hb' : ∀ z ∈ ball (0:E) (ρ/2), ‖fderiv ℂ H z‖ ≤ 2 * M / (ρ/2) := by
      intro z hz
      refine Complex.norm_fderiv_le_div_of_mapsTo_ball
        (hd.differentiableOn.mono (hsub z hz)) ?_ (half_pos hρ)
      intro w hw
      rw [mem_closedBall, dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb _ (hsub z hz hw))
        (hb _ (hsub z hz (mem_ball_self (half_pos hρ)))))
    have he := h (E →L[ℂ] F) (fderiv ℂ H) _ (by positivity) hd' hb'
    have h₀ : (0:E) ∈ ball (0:E) (ρ/2) := mem_ball_self (half_pos hρ)
    let L := ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ
    have hr : fderiv ℝ H =ᶠ[𝓝 0] L ∘ fderiv ℂ H := by
      filter_upwards [ball_mem_nhds (0:E) hρ] with z hz
      exact (hd z hz).differentiableAt.fderiv_restrictScalars ℝ
    have hs : ContDiffAt ℝ ∞ (fderiv ℂ H) 0 := ((hd' 0 h₀).restrictScalars (𝕜 := ℝ)).contDiffAt
    rw [← norm_iteratedFDeriv_fderiv, (hr.iteratedFDeriv ℝ n).eq_of_nhds,
      L.norm_iteratedFDeriv_comp_left hs (by exact_mod_cast le_top)]
    exact he.trans_eq (by ring)

/-- The joint extension is uniform in the function. -/
theorem extension [Nonempty ι] : ∃ ρ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ f : (ι → ℝ) → ℝ,
    ContinuousOn f (closedBall 0 1) → Sections f 1 1 → ∃ H : (ι → ℂ) → ℂ,
      AnalyticOnNhd ℂ H (ball 0 ρ) ∧ (∀ z ∈ ball 0 ρ, ‖H z‖ ≤ C) ∧
        ∀ x ∈ ball (0 : ι → ℝ) ρ, H (fun i => (x i : ℂ)) = (f x : ℂ) := by
  let b := 1 / (4 * Real.pi)
  have hb : 0 < b := by positivity
  have hb' : b < 1 / (2 * Real.pi) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨s, hs, C, hC, hF⟩ := exists_uniform_analytic_extension_of_mFourierCoeff_decay
    (d := ι) zero_le_one (by positivity : 0 < 2 * Real.pi * b)
  obtain ⟨ρ, hρ, W, hW, hWs, hWr⟩ := exists_analytic_sine_inverse_chart (ι := ι)
    (by positivity : 0 < 1 / Real.exp 1) hs
  refine ⟨ρ, hρ, C, hC, fun f hf hsec => ?_⟩
  obtain ⟨q, hq, hstrip⟩ := exists_periodic_sine_sections_fixed one_pos hf hsec
  obtain ⟨F, hF, hFb, hFr⟩ := hF q fun k i => by
    simpa only [neg_mul, mul_assoc] using
      norm_mFourierCoeff_le_of_strip q.continuous hb hb' k i (hstrip i)
  refine ⟨F ∘ W, hF.comp hW fun z hz => hWs z hz, fun z hz => hFb _ (hWs z hz), fun x hx => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hWr x hx
  rw [comp_apply, hu, hFr, hq, hu']

private def embed : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

omit [DecidableEq ι] in
private theorem embed_norm (x : ι → ℝ) : ‖embed x‖ = ‖x‖ := by
  simp [embed, Pi.norm_def]

omit [DecidableEq ι] in
private theorem embed_mem {ρ : ℝ} {x : ι → ℝ} (hx : x ∈ ball 0 ρ) :
    embed x ∈ ball (0 : ι → ℂ) ρ := by
  rw [mem_ball_zero_iff, embed_norm]
  exact mem_ball_zero_iff.mp hx

omit [DecidableEq ι] in
private theorem embed_le : ‖(embed : (ι → ℝ) →L[ℝ] (ι → ℂ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [embed_norm, one_mul]

omit [DecidableEq ι] in
private theorem embed_smooth {ρ : ℝ} {H : (ι → ℂ) → ℂ} (hs : ContDiffOn ℝ ∞ H (ball 0 ρ)) :
    ContDiffOn ℝ ∞ (H ∘ embed) (ball 0 ρ) :=
  hs.comp (embed (ι := ι)).contDiff.contDiffOn fun _ hx => embed_mem hx

omit [DecidableEq ι] in
private theorem embed_bound {ρ : ℝ} (hρ : 0 < ρ) {H : (ι → ℂ) → ℂ}
    (hs : ContDiffOn ℝ ∞ H (ball 0 ρ)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (H ∘ embed) 0‖ ≤ ‖iteratedFDeriv ℝ n H 0‖ := by
  have h₀ : embed (0 : ι → ℝ) ∈ ball (0 : ι → ℂ) ρ := embed_mem (mem_ball_self hρ)
  have h := norm_comp_right (embed (ι := ι)) (x := 0) isOpen_ball hs h₀ n
  rw [map_zero] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) embed_le))

omit [DecidableEq ι] in
private theorem trace_bound {ρ : ℝ} (hρ : 0 < ρ) {H : (ι → ℂ) → ℂ} {f : (ι → ℝ) → ℝ}
    (hs : ContDiffOn ℝ ∞ H (ball 0 ρ))
    (hr : ∀ x ∈ ball (0 : ι → ℝ) ρ, H (embed x) = (f x : ℂ)) (n : ℕ) :
    ContDiffOn ℝ ∞ f (ball 0 ρ) ∧ ‖iteratedFDeriv ℝ n f 0‖ ≤ ‖iteratedFDeriv ℝ n H 0‖ := by
  have he : ∀ x ∈ ball (0 : ι → ℝ) ρ, f x = (Complex.reCLM ∘ (H ∘ embed)) x := by
    intro x hx
    simp only [comp_apply, hr x hx, Complex.reCLM_apply, Complex.ofReal_re]
  have hs' := embed_smooth hs
  refine ⟨(Complex.reCLM.contDiff.comp_contDiffOn hs').congr he, ?_⟩
  have he' : f =ᶠ[𝓝 0] Complex.reCLM ∘ (H ∘ embed) :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds _ hρ) he
  rw [(he'.iteratedFDeriv ℝ n).eq_of_nhds]
  have hb := Complex.reCLM.norm_iteratedFDeriv_comp_left (n := n)
    (hs'.contDiffAt (ball_mem_nhds _ hρ)) (by exact_mod_cast le_top)
  rw [Complex.reCLM_norm, one_mul] at hb
  exact hb.trans (embed_bound hρ hs n)

theorem derivative_unit [Nonempty ι] (n : ℕ) : ∃ ρ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ f : (ι → ℝ) → ℝ,
    ContinuousOn f (closedBall 0 1) → Sections f 1 1 →
      ContDiffOn ℝ ∞ f (ball 0 ρ) ∧ ‖iteratedFDeriv ℝ n f 0‖ ≤ C := by
  obtain ⟨ρ, hρ, M, hM, h⟩ := extension (ι := ι)
  obtain ⟨C, hC, hc⟩ := norm_iterated (E := ι → ℂ) n hρ
  refine ⟨ρ, hρ, C * M, by positivity, fun f hf hsec => ?_⟩
  obtain ⟨H, hd, hb, hr⟩ := h f hf hsec
  have hs : ContDiffOn ℝ ∞ H (ball 0 ρ) := fun z hz =>
    ((hd z hz).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  obtain ⟨h₁, h₂⟩ := trace_bound hρ hs hr n
  exact ⟨h₁, h₂.trans (hc ℂ H M hM hd hb)⟩

/-- The radius r and the bound B enter by scaling. -/
theorem derivative [Nonempty ι] (n : ℕ) : ∃ C ≥ (0:ℝ), ∀ (f : (ι → ℝ) → ℝ) (r B : ℝ),
    0 < r → 0 < B → ContinuousOn f (closedBall 0 r) → Sections f r B →
      ‖iteratedFDeriv ℝ n f 0‖ ≤ C * B * r⁻¹ ^ n := by
  obtain ⟨ρ, hρ, C, hC, h⟩ := derivative_unit (ι := ι) n
  refine ⟨C, hC, fun f r B hr hB hf hsec => ?_⟩
  let g := fun x : ι → ℝ => B⁻¹ * f (r • x)
  have hn (x : ι → ℝ) (hx : ‖x‖ ≤ 1) : ‖r • x‖ ≤ r := by
    rw [norm_smul_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hx
  have hg : ContinuousOn g (closedBall 0 1) := by
    refine continuousOn_const.mul (hf.comp (continuous_const_smul r).continuousOn fun x hx => ?_)
    simpa using hn x (by simpa using hx)
  have hg' : Sections g 1 1 := by
    intro i u hu
    obtain ⟨G, hd, hb, ht⟩ := hsec i (r • u) (hn u hu)
    have hm : Set.MapsTo (fun z : ℂ => (r:ℂ) * z) (ball 0 (2*1)) (ball 0 (2*r)) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm 2 r]
      exact mul_lt_mul_of_pos_left (by simpa using hz) hr
    refine ⟨fun z => (B:ℂ)⁻¹ * G ((r:ℂ) * z), ?_, fun z hz => ?_, fun t ht' => ?_⟩
    · exact (hd.comp (by fun_prop) hm).const_mul _
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB.le,
        inv_mul_le_iff₀ hB, mul_one]
      exact hb _ (hm hz)
    · have hrt : |r * t| ≤ r := by
        rw [abs_mul, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le ht'
      have hu' : r • update u i t = update (r • u) i (r * t) := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [hj]
      simp only [g, hu', Complex.ofReal_mul, Complex.ofReal_inv, ← ht _ hrt]
  obtain ⟨hs, hb⟩ := h g hg hg'
  let A : (ι → ℝ) →L[ℝ] (ι → ℝ) := r⁻¹ • ContinuousLinearMap.id ℝ _
  have hA : ‖A‖ ≤ r⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun x => ?_
    simp [A, norm_smul, abs_of_pos hr]
  have hf' : f = (B • ContinuousLinearMap.id ℝ ℝ) ∘ (g ∘ A) := by
    funext x
    simp [g, A, smul_smul, hr.ne', hB.ne']
  have h₀ : A 0 ∈ ball (0 : ι → ℝ) ρ := by simpa using hρ
  have hc : ContDiffAt ℝ ∞ (g ∘ A) 0 :=
    ((hs.contDiffAt (isOpen_ball.mem_nhds h₀)).comp 0 A.contDiff.contDiffAt)
  rw [hf']
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hc
    (by exact_mod_cast le_top)).trans ?_
  have hB' : ‖(B • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)‖ ≤ B :=
    ContinuousLinearMap.opNorm_le_bound _ hB.le fun x => by simp [abs_of_pos hB]
  have hg₀ := norm_comp_right A isOpen_ball hs h₀ n
  rw [map_zero] at hg₀
  refine (mul_le_mul hB' (hg₀.trans (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hA n)
    (by positivity) hC)) (norm_nonneg _) hB.le).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Chart
end
