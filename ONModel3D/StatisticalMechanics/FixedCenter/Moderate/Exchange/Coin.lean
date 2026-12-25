module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Safe
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Replace the spins at a random set of sites by fresh values. The density of the
new law is bounded by a constant for each replaced site, and the set may be
chosen afterwards at the price of the logarithm of its probability,
research/critical-state/work/moderate.md, section 7.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open LayerBridge.Capacity (splice splice_preserving mean_mono mean_const_mul)
open scoped ComplexConjugate

variable {N : ℕ+} {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {u v : E → I} {J : E → ℝ}

omit [DecidableEq I] in
theorem prior_sfinite (I : Type) [Fintype I] (N : ℕ+) : SFinite (prior I N) := by
  have : IsProbabilityMeasure (prior I N) := Measure.pi.instIsProbabilityMeasure _
  have : IsFiniteMeasure (prior I N) := inferInstance
  have : SigmaFinite (prior I N) := inferInstance
  infer_instance

omit [Fintype I] in
theorem continuous_splice (S : Finset I) :
    Continuous fun p : (I → Spin N) × (I → Spin N) => splice S p.1 p.2 := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun p : (I → Spin N) × (I → Spin N) => p.1 i :=
    (continuous_apply i).comp continuous_fst
  have h2 : Continuous fun p : (I → Spin N) × (I → Spin N) => p.2 i :=
    (continuous_apply i).comp continuous_snd
  by_cases h : i ∈ S
  · simpa only [splice, h, ite_true] using h2
  · simpa only [splice, h, ite_false] using h1

omit [Fintype I] in
/-- The integrand of the fresh values. -/
theorem continuous_fresh {F : (I → Spin N) → ℝ} (hF : Continuous F) (S : Finset I) :
    Continuous fun p : (I → Spin N) × (I → Spin N) =>
      (∏ i ∈ S, safe (p.2 i)) * F (splice S p.1 p.2) := by
  have h1 : Continuous fun p : (I → Spin N) × (I → Spin N) => ∏ i ∈ S, safe (p.2 i) :=
    continuous_finsetProd _ fun i _ => continuous_safe.comp
      ((continuous_apply i).comp continuous_snd)
  have h2 : Continuous fun p : (I → Spin N) × (I → Spin N) => F (splice S p.1 p.2) :=
    hF.comp (continuous_splice S)
  exact h1.mul h2

omit [Fintype I] in
/-- The energy changes by a bounded amount for every replaced site. -/
theorem exchange_splice (hJ : ∀ e, 0 ≤ J e) {D : ℝ}
    (hD : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) (S : Finset I)
    (σ y : I → Spin N) :
    exchange u v J σ ≤ exchange u v J (splice S σ y) + 2 * D * S.card := by
  have hb (s t : Spin N) : |inner ℝ s.val t.val| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]
  have h (e : E) : J e * inner ℝ (σ (u e)).val (σ (v e)).val ≤
      J e * inner ℝ (splice S σ y (u e)).val (splice S σ y (v e)).val +
        2 * ∑ i ∈ S, (if u e = i ∨ v e = i then J e else 0) := by
    by_cases he : u e ∈ S ∨ v e ∈ S
    · obtain ⟨i,hi,hie⟩ : ∃ i ∈ S, u e = i ∨ v e = i := by
        rcases he with he | he
        exacts [⟨_,he,.inl rfl⟩,⟨_,he,.inr rfl⟩]
      have h1 := Finset.single_le_sum (f := fun i => if u e = i ∨ v e = i then J e else 0)
        (fun i _ => by split; exacts [hJ e, le_rfl]) hi
      simp only [hie, ite_true] at h1
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hb (σ (u e)) (σ (v e)))).2 (hJ e)
      have h3 := mul_le_mul_of_nonneg_left
        (abs_le.mp (hb (splice S σ y (u e)) (splice S σ y (v e)))).1 (hJ e)
      linarith only [h1, h2, h3]
    · rw [not_or] at he
      have h0 : 0 ≤ ∑ i ∈ S, (if u e = i ∨ v e = i then J e else 0) :=
        Finset.sum_nonneg fun i _ => by split; exacts [hJ e, le_rfl]
      simp only [splice, he.1, he.2, ite_false]
      linarith only [h0]
  refine (Finset.sum_le_sum fun e _ => h e).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∑ i ∈ S, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ S.card * D := by
    refine (Finset.sum_le_sum fun i _ => hD i).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [exchange]
  linarith only [h2]

/-- The average over the replaced sets and the fresh values. -/
def trial (D ε : ℝ) (F : (I → Spin N) → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ S : Finset I, ε ^ S.card * (1-ε) ^ (Fintype.card I - S.card) *
    (Real.exp (-(2 * D * S.card)) *
      ∫ y, (∏ i ∈ S, safe (y i)) * F (splice S σ y) ∂prior I N)

theorem continuous_trial {F : (I → Spin N) → ℝ} (hF : Continuous F) (D ε : ℝ) :
    Continuous (trial D ε F) := by
  refine continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_const.mul ?_)
  have h : Continuous (Function.uncurry fun (σ y : I → Spin N) =>
      (∏ i ∈ S, safe (y i)) * F (splice S σ y)) := continuous_fresh hF S
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := prior I N) h isCompact_univ

theorem mean_trial_le (hJ : ∀ e, 0 ≤ J e) {D ε : ℝ}
    (hD : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {F : (I → Spin N) → ℝ} (hF : Continuous F) (hn : ∀ σ, 0 ≤ F σ) :
    mean (exchange u v J) (trial D ε F) ≤ mean (exchange u v J) F := by
  let H : (I → Spin N) → ℝ := exchange u v J
  have hH : Continuous H := LayerBridge.Capacity.continuous_exchange u v J N
  let m := prior I N
  have : SFinite (prior I N) := prior_sfinite I N
  have : SFinite m := prior_sfinite I N
  have hi {G : (I → Spin N) → ℝ} (hG : Continuous G) : Integrable G m :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have key (S : Finset I) : (∫ σ, (Real.exp (-(2 * D * S.card)) *
      ∫ y, (∏ i ∈ S, safe (y i)) * F (splice S σ y) ∂m) * Real.exp (H σ) ∂m) ≤
        ∫ σ, F σ * Real.exp (H σ) ∂m := by
    let G (p : (I → Spin N) × (I → Spin N)) : ℝ := F p.1 * Real.exp (H p.1)
    have hG : Continuous G := (hF.comp continuous_fst).mul (hH.comp continuous_fst).rexp
    have hs := splice_preserving (N := N) S
    have h2 : (∫ p, G (splice S p.1 p.2,splice S p.2 p.1) ∂m.prod m) = ∫ σ, F σ * Real.exp (H σ) ∂m := by
      rw [← integral_map (φ := fun p : (I → Spin N) × (I → Spin N) =>
        (splice S p.1 p.2,splice S p.2 p.1)) hs.aemeasurable hG.aestronglyMeasurable, hs.map_eq,
        integral_prod _ (hG.integrable_of_hasCompactSupport (.of_compactSpace _))]
      simp [G]
      rfl
    let K (p : (I → Spin N) × (I → Spin N)) : ℝ := Real.exp (-(2 * D * S.card)) *
      ((∏ i ∈ S, safe (p.2 i)) * F (splice S p.1 p.2)) * Real.exp (H p.1)
    have hK : Continuous K := (continuous_const.mul (continuous_fresh hF S)).mul
      (hH.comp continuous_fst).rexp
    have hGs : Continuous fun p : (I → Spin N) × (I → Spin N) =>
        G (splice S p.1 p.2,splice S p.2 p.1) :=
      hG.comp ((continuous_splice S).prodMk ((continuous_splice S).comp continuous_swap))
    rw [← h2]
    have h3 : (∫ σ, (Real.exp (-(2 * D * S.card)) *
        ∫ y, (∏ i ∈ S, safe (y i)) * F (splice S σ y) ∂m) * Real.exp (H σ) ∂m) =
          ∫ p, K p ∂m.prod m := by
      rw [integral_prod _ (hK.integrable_of_hasCompactSupport (.of_compactSpace _))]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [K]
      rw [integral_mul_const, integral_const_mul]
    rw [h3]
    refine integral_mono (hK.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hGs.integrable_of_hasCompactSupport (.of_compactSpace _)) fun p => ?_
    have h4 := exchange_splice hJ hD S p.1 p.2
    have h5 : Real.exp (-(2 * D * S.card)) * Real.exp (H p.1) ≤
        Real.exp (H (splice S p.1 p.2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [h4])
    have h6 : ∏ i ∈ S, safe (p.2 i) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => safe_nonneg _) fun _ _ => safe_le_one _
    have h7 := mul_le_mul_of_nonneg_left h5 (hn (splice S p.1 p.2))
    have h8 := mul_le_mul_of_nonneg_right h6 (mul_nonneg (hn (splice S p.1 p.2))
      (mul_nonneg (Real.exp_pos (-(2 * D * S.card))).le (Real.exp_pos (H p.1)).le))
    simp only [K, G]
    linarith only [h7, h8]
  rw [mean, mean]
  refine div_le_div_of_nonneg_right ?_ (LeeYang.partition_pos hH).le
  have hc (S : Finset I) : Continuous fun σ : I → Spin N => (Real.exp (-(2 * D * S.card)) *
      ∫ y, (∏ i ∈ S, safe (y i)) * F (splice S σ y) ∂m) * Real.exp (H σ) := by
    refine (continuous_const.mul ?_).mul hH.rexp
    have h : Continuous (Function.uncurry fun (σ y : I → Spin N) =>
        (∏ i ∈ S, safe (y i)) * F (splice S σ y)) := continuous_fresh hF S
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := m) h isCompact_univ
  have he : (∫ σ, trial D ε F σ * Real.exp (H σ) ∂m) = ∑ S : Finset I,
      ε ^ S.card * (1-ε) ^ (Fintype.card I - S.card) *
        ∫ σ, (Real.exp (-(2 * D * S.card)) *
          ∫ y, (∏ i ∈ S, safe (y i)) * F (splice S σ y) ∂m) * Real.exp (H σ) ∂m := by
    rw [Finset.sum_congr rfl fun S _ => (integral_const_mul _ _).symm,
      ← integral_finsetSum _ fun S _ => (hi (hc S)).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [trial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  change (∫ σ, trial D ε F σ * Real.exp (H σ) ∂m) ≤ ∫ σ, F σ * Real.exp (H σ) ∂m
  rw [he]
  refine (Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (key S)
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _))).trans_eq ?_
  rw [← Finset.sum_mul, Fintype.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, one_mul]

/-- Any set of replaced sites gives a lower bound. -/
theorem le_trial {D ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {F : (I → Spin N) → ℝ} (hF : Continuous F)
    (hn : ∀ σ, 0 ≤ F σ) (S : Finset I) (σ : I → Spin N) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ y, (∀ i ∈ S, 0 < safe (y i)) → L ≤ F (splice S σ y)) :
    (ε * Real.exp (-(2 * D)) * room N) ^ S.card * (1-ε) ^ Fintype.card I * L ≤ trial D ε F σ := by
  let m := prior I N
  have hs (T : Finset I) (y : I → Spin N) : 0 ≤ ∏ i ∈ T, safe (y i) :=
    Finset.prod_nonneg fun _ _ => safe_nonneg _
  have hq : 0 ≤ 1 - ε := sub_nonneg.mpr h1
  have h2 (T : Finset I) : 0 ≤ ε ^ T.card * (1-ε) ^ (Fintype.card I - T.card) *
      (Real.exp (-(2 * D * T.card)) * ∫ y, (∏ i ∈ T, safe (y i)) * F (splice T σ y) ∂m) :=
    mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg hq _)) (mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun y => mul_nonneg (hs T y) (hn _)))
  refine le_trans ?_ (Finset.single_le_sum (fun T _ => h2 T) (Finset.mem_univ S))
  have h3 : room N ^ S.card * L ≤ ∫ y, (∏ i ∈ S, safe (y i)) * F (splice S σ y) ∂m := by
    rw [← integral_safe S, ← integral_mul_const]
    have hc : Continuous fun y : I → Spin N => ∏ i ∈ S, safe (y i) :=
      continuous_finsetProd _ fun i _ => continuous_safe.comp (continuous_apply i)
    refine integral_mono ((hc.mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (((continuous_fresh hF S).comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (.of_compactSpace _)) fun y => ?_
    by_cases hy : ∀ i ∈ S, 0 < safe (y i)
    · exact mul_le_mul_of_nonneg_left (h y hy) (hs S y)
    · obtain ⟨i,hi⟩ := not_forall.mp hy
      obtain ⟨hi,hz⟩ := Classical.not_imp.mp hi
      have h4 : ∏ i ∈ S, safe (y i) = 0 :=
        Finset.prod_eq_zero hi (le_antisymm (not_lt.mp hz) (safe_nonneg _))
      simp only [h4, zero_mul, le_refl]
  have h5 : (1-ε) ^ Fintype.card I ≤ (1-ε) ^ (Fintype.card I - S.card) :=
    pow_le_pow_of_le_one hq (sub_le_self _ h0) (Nat.sub_le _ _)
  have h6 : Real.exp (-(2 * D)) ^ S.card = Real.exp (-(2 * D * S.card)) := by
    rw [← Real.exp_natCast_mul]
    exact congrArg _ (by ring)
  have hr := (room_pos N).le
  calc
    _ = ε ^ S.card * (1-ε) ^ Fintype.card I * (Real.exp (-(2 * D * S.card)) *
        (room N ^ S.card * L)) := by
      rw [mul_pow, mul_pow, h6]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h5 (pow_nonneg h0 _))
      (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg hr _) hL))
      (mul_nonneg (pow_nonneg h0 _) (pow_nonneg hq _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
