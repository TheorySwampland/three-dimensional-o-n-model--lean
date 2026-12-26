module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Probe

/-! A normalized dual test for an integer moment. Pairing costs only the required
moment order of the other slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open MeasureTheory Finset Cumulant

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {q D : ℕ} {Z Y : Ω → ℝ}

theorem tame_lp (h : Tame Z) (μ : Measure Ω) [IsFiniteMeasure μ] (p : ENNReal) :
    MemLp Z p μ := by
  obtain ⟨hm,C,hC⟩ := h
  exact MemLp.of_bound hm.aestronglyMeasurable C (.of_forall hC)

/-- The absolute value of the test is a power of a function with unit moment. -/
structure Dual (μ : Measure Ω) (q : ℕ) (Z : Ω → ℝ) : Prop where
  order : 2 ≤ q
  tame : Tame Z
  source : ∃ Y, Tame Y ∧ (∫ ω, |Y ω| ^ q ∂μ ≤ 1) ∧ ∀ ω, |Z ω| = |Y ω|^(q-1)

omit [IsProbabilityMeasure μ] in
theorem Dual.norm (h : Dual μ q Z) :
    ∫ ω, |Z ω| ^ (q:ℝ).conjExponent ∂μ ≤ 1 := by
  obtain ⟨Y,_,hm,he⟩ := h.source
  have hq := h.order
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  refine le_of_eq_of_le (integral_congr_ae (.of_forall fun ω => ?_)) hm
  dsimp only
  rw [he,← Real.rpow_natCast_mul (abs_nonneg _), Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_one, Real.conjExponent, mul_div_cancel₀ _ (by linarith : (q:ℝ)-1 ≠ 0), Real.rpow_natCast]

theorem Dual.pairs [Fintype ι] (h : Dual μ q Z) (hD : q*(Fintype.card ι+1) ≤ D) :
    Pairs μ ι D Z := by
  intro s G H _ hG hH hs
  have hq := h.order
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hC := Real.HolderConjugate.conjExponent hq'
  have ht := Tame.prod s (fun i hi => (hG i hi).abs)
  have hm := integral_mul_le_Lp_mul_Lq_of_nonneg hC.symm
    (.of_forall fun ω => abs_nonneg (Z ω)) (.of_forall fun ω =>
      prod_nonneg (s := s) fun i _ => abs_nonneg (G i ω))
    (tame_lp h.tame.abs μ _) (tame_lp ht μ _)
  have hp : ∫ ω, (∏ i ∈ s, |G i ω|) ^ (q:ℝ) ∂μ ≤ (∏ i ∈ s, H i)^q := by
    have h₁ := mean_prod (μ := μ) (D := #s) s (G := fun i ω => |G i ω| ^ q)
      (H := fun i => H i ^ q) le_rfl (fun i hi => (hG i hi).abs.pow _)
      (fun i hi => pow_pos (hH i hi) _) fun i hi p h1 h2 => by
        simp only [abs_pow,abs_abs,← pow_mul]
        have hc := card_le_univ s
        rw [Fintype.card_option] at hc
        exact hs i hi _ (Nat.mul_pos (by omega) h1)
          ((Nat.mul_le_mul_left _ (h2.trans hc)).trans hD)
    simpa only [Real.rpow_natCast,prod_pow,abs_pow,abs_abs] using h₁
  have h₀ : 0 ≤ ∫ ω, |Z ω| ^ (q:ℝ).conjExponent ∂μ :=
    integral_nonneg fun _ => by positivity
  have h₁ : 0 ≤ ∫ ω, (∏ i ∈ s, |G i ω|) ^ (q:ℝ) ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (prod_nonneg fun _ _ => abs_nonneg _) _
  refine hm.trans ?_
  refine (mul_le_of_le_one_left (Real.rpow_nonneg h₁ _)
    (Real.rpow_le_one h₀ h.norm (one_div_nonneg.mpr hC.symm.nonneg))).trans ?_
  rw [one_div]
  exact (Real.rpow_le_rpow h₁ hp (inv_nonneg.mpr hC.nonneg)).trans_eq
    (Real.pow_rpow_inv_natCast (prod_nonneg fun i hi => (hH i hi).le) (by omega))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
