module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Band.Balance
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Band.Iteration
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Transfer

/-! Two independent copies with the improved exponent of
`response/entropy.md` (1). The exterior field on the conditioned copy is
handled by the regularized inverse Laplacian. On the conditioning copy the
individual projected moments are summed at their own frequency scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band

open Filter MeasureTheory LeeYang PhaseDiagram
open Five.Band (Space reading continuous_reading LinearCost exists_resolvent)
open scoped InnerProductSpace

private theorem conditioned {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ} {Z : Ω → Space k}
    {S : Space k →ₗ[ℝ] Space k} {t P B D : ℝ}
    (hZ : Continuous Z) (h : LinearCost μ Z S P B)
    (hi : (∫ x, Real.exp (B*t^2*⟪Z x, S (Z x)⟫_ℝ) ∂μ) ≤ Real.exp D) :
    (∫ x, ∫ y, Real.exp (t * ⟪Z x, Z y⟫_ℝ) ∂μ ∂μ) ≤ Real.exp (P + D) := by
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le)
  rw [← integral_const_mul]
  have hc : Continuous fun x => Real.exp (B*t^2*⟪Z x, S (Z x)⟫_ℝ) :=
    ((hZ.inner (S.continuous_of_finiteDimensional.comp hZ)).const_mul _).rexp
  refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    ((hc.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) (.of_forall fun x => ?_)
  have he := h (t • Z x)
  simp only [real_inner_smul_left, map_smul, real_inner_smul_right] at he
  refine he.trans_eq ?_
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

variable {N : ℕ+}

/-- The common pressure constant is uniform in the field. The volume threshold
is allowed to depend on the field. -/
theorem replica {β : ℝ} (hβ : 0 < β) {F : Spin N → ℝ} (hF : Continuous F)
    (hg : PolynomialField.Dominated β F)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ᶠ k in atTop,
      Real.log (mean (Large.action β (dyadicProjection k)) (fun σ =>
        Real.exp (s * ∑ x, F (σ x)))) ≤ C * |s| ^ Four.r * Fintype.card (DyadicTorus k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ᶠ k in atTop,
      let H := Large.action (N := N) β (dyadicProjection k)
      Real.log (mean H (fun σ => mean H (fun η => Real.exp (t * ∑ x, F (σ x) * F (η x))))) ≤
        C * t ^ Four.harmonic * Fintype.card (DyadicTorus k) := by
  obtain ⟨D,hD,hd⟩ := hp
  obtain ⟨A,hA,ha⟩ := fields hβ.le hF hD hd
  obtain ⟨G,hG,hg⟩ := hg
  let B := 4*A+2*G
  have hB : 0 < B := by unfold B; positivity
  let f : C(Spin N, ℝ) := ⟨F,hF⟩
  let L := unitCost A + ‖f‖^2
  have hL : unitCost A ≤ L := le_add_of_nonneg_right (sq_nonneg _)
  have hf (x : Spin N) : F x ^ 2 ≤ L :=
    (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg f)]; exact f.norm_coe_le_norm x)).trans
      (le_add_of_nonneg_left (unitCost_pos hA).le)
  obtain ⟨C,hC,hc⟩ := balance hA hB ((unitCost_pos hA).trans_le hL)
  refine ⟨C,hC, fun t ht ht' => ?_⟩
  obtain ⟨p,τ,hp',hτ,he,hsmall,hcost⟩ := hc t ht ht'
  filter_upwards [ha.source hF hA hg hG hτ, ha.control hF hA hL hf hp' (by positivity) hsmall]
    with k hk hq
  obtain ⟨S,hS,hs⟩ := exists_resolvent (sq_pos_of_pos hp') k
  rw [he] at hk
  have hu := conditioned (continuous_reading hF) (hk S hs) (hq S hS hs)
  refine (Real.log_le_iff_le_exp (Five.Harmonic.pair_pos β (dyadicProjection k) hF t)).mpr ?_
  simp only [Large.Angle.mean_action]
  simp only [PiLp.inner_apply, Real.inner_apply, reading] at hu
  refine hu.trans_eq ?_
  rw [← hcost]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band
end
