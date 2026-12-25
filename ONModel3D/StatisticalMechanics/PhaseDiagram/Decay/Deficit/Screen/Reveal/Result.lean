module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Reveal.Kept
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The overlap of two independent configurations on a large kept part, for positively
correlated signals and without reference to the model: (1) in
non-gaussianity/positive/coarse.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

theorem read_combine {V Ω I : Type} [Fintype V] [Fintype I] (q : V → Ω → ℝ) (vec : I → V → ℝ)
    (t : I → ℝ) (ω : Ω) :
    read q (fun x => ∑ i, t i * vec i x) ω = ∑ i, t i * read q (vec i) ω := by
  simp only [read, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem gather_pow {θ B β : ℝ} {r : ℕ} (h : 0 ≤ θ * B) (hβ : β = θ * B) (hr : 1 ≤ r) :
    2 ^ (2*r) * ((192 * θ * B * √r) ^ (2*r) + β ^ (2*r)) ≤ (768 * (θ * B) * √r) ^ (2*r) := by
  have h1 : 1 ≤ √(r:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  have h2 : β ≤ 192 * θ * B * √r := by nlinarith
  have h3 := pow_le_pow_left₀ (hβ ▸ h) h2 (2*r)
  have h4 : (2:ℝ) ≤ 2 ^ (2*r) := le_self_pow₀ (by norm_num) (by omega)
  have h5 : 0 ≤ (192 * θ * B * √r) ^ (2*r) := (even_two_mul r).pow_nonneg _
  calc _ ≤ 2 ^ (2*r) * (2 ^ (2*r) * (192 * θ * B * √r) ^ (2*r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [mul_le_mul_of_nonneg_right h4 h5]
    _ = _ := by
        rw [← mul_pow, ← mul_pow]
        ring_nf

/-- The overlap estimate. -/
theorem reveal_overlap : ∃ C ≥ (1:ℝ), ∀ {V Ω I : Type} [Fintype V] [Fintype I]
    [MeasurableSpace Ω] (q : V → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ],
    Report.Signal q → (∀ x y, Report.Correlated q μ (q x) (q y)) →
      ∀ (vec : I → V → ℝ) (a b u : ℝ), 0 < a → 0 < b → 1 ≤ u →
        (Fintype.card I : ℝ) ≤ Real.exp u →
    let U := fun i ω => ∑ x, vec i x * q x ω
    let X := fun i ω => U i ω - ∫ ω', U i ω' ∂μ
    let T := fun ω => ∑ i, ∑ x, |vec i x| * q x ω
    (∫ ω, Real.exp (|T ω - ∫ ω', T ω' ∂μ| / b) ∂μ ≤ Real.exp u) →
      (∀ i, ∫ ω, Real.exp (|X i ω| / a) ∂μ ≤ Real.exp u) →
        ∀ n : ℕ, ∃ e : Ω → ℝ, Measurable e ∧ (∀ ω, 0 ≤ e ω ∧ e ω ≤ 1) ∧
          (1 - ∫ ω, e ω ∂μ ≤ C * Real.exp (-u)) ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n →
            ∫ ω, ∫ ω', e ω * e ω' * |∑ i, X i ω * X i ω'| ^ (2*r) ∂μ ∂μ ≤
              (C * a * b * u^(5/2:ℝ) * Real.sqrt r) ^ (2*r) := by
  refine ⟨2304, by norm_num, fun {V Ω I} _ _ _ q μ _ hq hc vec a b u ha hb hu hI => ?_⟩
  intro U X T hT hXe n
  have hq' := hq.regular μ
  have hu0 : 0 < u := by linarith
  let W : V → ℝ := fun x => ∑ i, |vec i x|
  have hW (x : V) : 0 ≤ W x := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hTW : T = read q W := by
    funext ω
    simp only [T, W, read, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hTW] at hT
  have hX (i : I) : Tame (X i) := tame_centre (tame_read hq (vec i)) _
  have hL : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  set L := ∑ x, W x with hLd
  set η := b / (L + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηL : L * η ≤ b := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  set θ := 3 * a * u with hθ
  have hθ0 : 0 < θ := by positivity
  set ε := η ^ 2 * (Real.exp (-u) / (Fintype.card V + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨K, P, E, hE⟩ := exists_revealed hq' hc hW hb hu hε0 n
    (tame_exp (tame_centre (tame_read hq W) _) hb).integrable hT
  have hsm (ω : Ω) := survive_mem (P := P) (μ := μ) (E := E) (η := η) (X := X) (κ := θ) hq' ω
  refine ⟨survive P q μ E η X θ, survive_measurable hq fun i => (hX i).1, hsm, ?_,
    fun r hr hrn => ?_⟩
  · refine (lost_survive hq (fun i => (hX i).1) ha hη0 hE fun i =>
      (tame_exp (hX i) ha).integrable).trans ?_
    have h1 : Real.exp (-(2 * u)) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Fintype.card V * ((η ^ 2)⁻¹ * ε) ≤ Real.exp (-u) := by
      rw [hε, inv_mul_cancel_left₀ (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith [Real.exp_pos (-u)]
    have h3 : ∑ i, Real.exp (-(θ / a)) * ∫ ω, Real.exp (|X i ω| / a) ∂μ ≤ Real.exp (-u) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        mul_le_mul_of_nonneg_left (hXe i) (Real.exp_pos _).le).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ]
      refine (mul_le_mul_of_nonneg_right hI (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add, hθ]
      congr 1
      field_simp
      ring
    linarith [Real.exp_pos (-u)]
  · have hs : u ^ (5/2:ℝ) = u * (u * √u) := by
      rw [show (5/2:ℝ) = 1 + (1 + 1/2) by norm_num, Real.rpow_add hu0, Real.rpow_add hu0,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hs1 : 1 ≤ u * √u := one_le_mul_of_one_le_of_one_le hu (Real.one_le_sqrt.mpr hu)
    set B := b * (u * √u) with hB
    have hB0 : 0 ≤ θ * B := by positivity
    have hF : 768 * (θ * B) * √r = 2304 * a * b * u ^ (5/2:ℝ) * √r := by
      rw [hs, hθ, hB]
      ring
    rw [← hF]
    have hR : 0 ≤ (768 * (θ * B) * √r) ^ (2*r) := by positivity
    have h1 (ω : Ω) : ∫ ω', survive P q μ E η X θ ω * survive P q μ E η X θ ω' *
        |∑ i, X i ω * X i ω'| ^ (2*r) ∂μ ≤ (768 * (θ * B) * √r) ^ (2*r) := by
      simp only [mul_assoc (survive P q μ E η X θ ω), (even_two_mul r).pow_abs]
      rw [integral_const_mul]
      by_cases h0 : survive P q μ E η X θ ω = 0
      · rwa [h0, zero_mul]
      · have h2 := small_of_survive h0
        let v : V → ℝ := fun x => ∑ i, X i ω * vec i x
        have hv (x : V) : |v x| ≤ θ * W x := by
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (h2 i) (abs_nonneg _)
        have h3 (ω' : Ω) : ∑ i, X i ω * X i ω' = read q v ω' - ∫ ω'', read q v ω'' ∂μ := by
          simp only [v, read_combine]
          rw [integral_finsetSum _ fun i _ => (integrable_read hq' (vec i)).const_mul _,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, ← mul_sub]
          rfl
        simp only [h3]
        have h4 := moment_survive (κ := θ) (β := θ * B) hq (fun i => (hX i).1) hE hθ0 hv (by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (hηL.trans ?_) hθ0.le
          exact le_mul_of_one_le_right hb.le hs1) hr hrn
        exact (mul_le_of_le_one_left (integral_nonneg fun ω' => mul_nonneg (hsm ω').1
          ((even_two_mul r).pow_nonneg _)) (hsm ω).2).trans (h4.trans (gather_pow hB0 rfl hr))
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun ω' =>
      mul_nonneg (mul_nonneg (hsm ω).1 (hsm ω').1) (by positivity)) (integrable_const _)
      (ae_of_all _ h1)).trans_eq ?_
    simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
