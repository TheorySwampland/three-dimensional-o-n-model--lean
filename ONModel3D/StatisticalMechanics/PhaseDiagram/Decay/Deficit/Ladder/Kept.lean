module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Drift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Mean

/-! The kept law of a protocol as a law of reports with a configuration: the density of a
time is the mean of the likelihood of the kept records, the signal is the reading with its gain plus
the drift of the kept law. The larger density uses a decreasing family of weights.
See positive/change.md (1) and positive/companion.md (1), (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k : ℕ}

/-- The sum over the next cell in terms of the cell. -/
theorem sum_block_succ (i : Fin K) (ξ : Record K) (f : Record K → ℝ) :
    2 * ∑ ξ' ∈ block (i.val+1) ξ, f ξ' = ∑ ξ' ∈ block i.val ξ, f ξ' +
      sign (ξ i) * ∑ ξ' ∈ block i.val ξ, f ξ' * sign (ξ' i) := by
  have hsub : block (i.val+1) ξ ⊆ block i.val ξ := fun ξ' h =>
    mem_block.mpr ((mem_block.mp h).mono (Nat.le_succ _))
  have h1 : ∑ ξ' ∈ block (i.val+1) ξ, f ξ' * (1 + sign (ξ i) * sign (ξ' i)) =
      ∑ ξ' ∈ block i.val ξ, f ξ' * (1 + sign (ξ i) * sign (ξ' i)) := by
    refine sum_subset hsub fun ξ' h h' => ?_
    have h2 : ξ i ≠ ξ' i := fun h3 => h' (mem_block.mpr fun l hl => by
      rcases (Nat.lt_succ_iff.mp hl).lt_or_eq with h4 | h4
      · exact mem_block.mp h l h4
      · rw [Fin.ext h4]; exact h3)
    have h3 : ξ' i = !ξ i := by
      cases h4 : ξ i <;> cases h5 : ξ' i <;> simp_all
    rw [h3, sign_not, mul_neg, sign_mul_self]
    ring
  have h2 : 2 * ∑ ξ' ∈ block (i.val+1) ξ, f ξ' =
      ∑ ξ' ∈ block (i.val+1) ξ, f ξ' * (1 + sign (ξ i) * sign (ξ' i)) := by
    rw [mul_sum]
    refine sum_congr rfl fun ξ' h => ?_
    rw [← mem_block.mp h i (Nat.lt_succ_self _), sign_mul_self]
    ring
  rw [h2, h1, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun ξ' _ => by ring

theorem card_block_succ (i : Fin K) (ξ : Record K) :
    2 * (#(block (i.val+1) ξ) : ℝ) = #(block i.val ξ) := by
  have h := sum_block_succ i ξ fun _ => 1
  have h1 := sum_sign (k := i.val) (i := i) le_rfl (X := fun _ => 1) (known_const 1) ξ
  simp only [sum_const, nsmul_eq_mul, mul_one, h1, mul_zero, add_zero] at h
  exact h

/-- The mean of the likelihood with the reading `G` over the records of a cell. -/
def Protocol.part (P : Protocol V K) (q : V → Ω → ℝ) (G : Record K → Ω → ℝ) (k : ℕ)
    (ξ : Record K) (ω : Ω) : ℝ :=
  (∑ ξ' ∈ block k ξ, P.like q K ξ' ω * G ξ' ω) / #(block k ξ)

/-- The mean of the next report in the kept law, for a known configuration. -/
def Protocol.keptSignal (P : Protocol V K) (q : V → Ω → ℝ) (G : Record K → Ω → ℝ) (i : Fin K)
    (ξ : Record K) (ω : Ω) : ℝ :=
  (∑ ξ' ∈ block i.val ξ, P.like q K ξ' ω * G ξ' ω * sign (ξ' i)) /
    ∑ ξ' ∈ block i.val ξ, P.like q K ξ' ω * G ξ' ω

theorem Protocol.keptSignal_eq (P : Protocol V K) (q : V → Ω → ℝ) (G : Record K → Ω → ℝ)
    (i : Fin K) (ξ : Record K) (ω : Ω) : P.keptSignal q G i ξ ω =
      P.gain i ξ * q (P.site i) ω + P.keepDrift q G i ξ ω := by
  rw [keptSignal, keepDrift]; ring

variable [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω}
  {G : Record K → Ω → ℝ} {ξ : Record K}

theorem Protocol.part_succ (hq : Regular q μ) (hG : ∀ ξ ω, 0 ≤ G ξ ω) (i : Fin K) (ξ : Record K)
    (ω : Ω) : P.part q G (i.val+1) ξ ω =
      P.part q G i.val ξ ω * (1 + sign (ξ i) * P.keptSignal q G i ξ ω) := by
  have h0 (ξ : Record K) : 0 ≤ P.like q K ξ ω * G ξ ω :=
    mul_nonneg (P.like_pos hq K ξ ω).le (hG ξ ω)
  have h1 := sum_block_succ i ξ fun ξ' => P.like q K ξ' ω * G ξ' ω
  have h2 := card_block_succ i ξ
  have h3 : (0:ℝ) < #(block (i.val+1) ξ) := by exact_mod_cast card_block_pos
  have key {S D Z n s : ℝ} (hn : 0 < n) (hS : 0 ≤ S) (h0 : S = 0 → Z = 0) (h : 2*Z = S + s*D) :
      Z / n = S / (2*n) * (1 + s * (D / S)) := by
    rcases hS.eq_or_lt with h4 | h4
    · rw [h0 h4.symm, ← h4]; simp
    · field_simp
      linarith
  rw [part, part, keptSignal, ← h2]
  refine key h3 (sum_nonneg fun ξ' _ => h0 ξ') (fun h4 => ?_) h1
  refine le_antisymm (le_trans ?_ h4.le) (sum_nonneg fun ξ' _ => h0 ξ')
  exact sum_le_sum_of_subset_of_nonneg (fun ξ' h =>
    mem_block.mpr ((mem_block.mp h).mono (Nat.le_succ _))) fun ξ' _ _ => h0 ξ'

/-- The kept law of a protocol, with a decreasing family `g` of weights which bounds `G`. -/
def Protocol.walk (P : Protocol V K) (hq : Regular q μ) (hG : ∀ ξ ω, 0 ≤ G ξ ω)
    (hG' : ∀ ξ, Integrable (G ξ) μ) (g : ℕ → Record K → Ω → ℝ) (hg : ∀ k ω, Known k fun ξ => g k ξ ω)
    (hg' : ∀ k ξ, Integrable (g k ξ) μ) (h1 : ∀ k ξ ω, g (k+1) ξ ω ≤ g k ξ ω)
    (h2 : ∀ k ξ ω, G ξ ω ≤ g k ξ ω) : Ladder.Walk μ K where
  density k ξ ω := P.part q G k ξ ω
  shadow k ξ ω := P.like q k ξ ω * g k ξ ω
  signal i ξ ω := P.keptSignal q G i ξ ω
  raw i ξ ω := P.gain i ξ * q (P.site i) ω
  density_nonneg k ξ ω := div_nonneg (sum_nonneg fun ξ' _ =>
    mul_nonneg (P.like_pos hq K ξ' ω).le (hG ξ' ω)) (Nat.cast_nonneg _)
  density_le k ξ ω := by
    have h3 : (0:ℝ) < #(block k ξ) := by exact_mod_cast card_block_pos
    rw [part, div_le_iff₀ h3]
    have h4 : ∑ ξ' ∈ block k ξ, P.like q K ξ' ω = P.like q k ξ ω * #(block k ξ) := by
      rcases le_total k K with hk | hk
      · have h5 := P.sum_like (q := q) (k := k) (m := k) le_rfl hk le_rfl
          (known_const (1:ℝ)) ξ ω
        simp only [one_mul] at h5
        rw [h5, sum_congr rfl fun ξ' h => P.known_like ω ξ' ξ (mem_block.mp h).symm, sum_const,
          nsmul_eq_mul, mul_comm]
      · rw [block_of_le hk, block_top, sum_singleton, P.like_of_le hk, card_singleton]
        simp
    calc _ ≤ ∑ ξ' ∈ block k ξ, P.like q K ξ' ω * g k ξ ω := sum_le_sum fun ξ' h =>
          mul_le_mul_of_nonneg_left ((h2 k ξ' ω).trans_eq (hg k ω ξ' ξ (mem_block.mp h).symm))
            (P.like_pos hq K ξ' ω).le
      _ = _ := by rw [← sum_mul, h4]; ring
  density_known k ω ξ ξ' h := by simp only [part, block_congr h]
  shadow_known k ω := (P.known_like ω).comp₂ (hg k ω) (· * ·)
  signal_known i ω ξ ξ' h := by simp only [keptSignal, block_congr h]
  raw_known i ω := (P.adapted i).comp (· * q (P.site i) ω)
  signal_le i ξ ω := by
    have h0 (ξ : Record K) : 0 ≤ P.like q K ξ ω * G ξ ω :=
      mul_nonneg (P.like_pos hq K ξ ω).le (hG ξ ω)
    rw [keptSignal, abs_div, abs_of_nonneg (sum_nonneg fun ξ' _ => h0 ξ')]
    refine div_le_one_of_le₀ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ξ' _ => ?_))
      (sum_nonneg fun ξ' _ => h0 ξ')
    rw [abs_mul, abs_of_nonneg (h0 ξ')]
    rcases sign_eq (ξ' i) with h | h <;> rw [h] <;> simp
  raw_le i ξ ω := by
    rw [abs_mul, abs_of_nonneg (P.nonneg i ξ)]
    exact (mul_le_mul (P.le_half i ξ) (hq.bound _ ω) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  density_integrable k ξ := (integrable_finsetSum _ fun ξ' _ => by
    simpa only [mul_comm] using P.integrable_mul hq K ξ' (hG' ξ')).div_const _
  shadow_integrable k ξ := by
    simpa only [mul_comm] using P.integrable_mul hq k ξ (hg' k ξ)
  signal_measurable i ξ := by
    have h3 (ξ : Record K) : AEStronglyMeasurable (fun ω => P.like q K ξ ω * G ξ ω) μ :=
      (P.like_measurable hq K ξ).mul (hG' ξ).aestronglyMeasurable
    exact ((Finset.aestronglyMeasurable_fun_sum _ fun ξ' _ =>
      (h3 ξ').mul_const _).aemeasurable.div (Finset.aestronglyMeasurable_fun_sum _ fun ξ' _ =>
        h3 ξ').aemeasurable).aestronglyMeasurable
  raw_measurable i ξ := (hq.measurable _).const_mul _
  density_succ i ξ ω := P.part_succ hq hG i ξ ω
  shadow_succ i ξ ω := by
    rw [P.like_succ i]
    have h3 := P.like_pos hq (i.val+1) ξ ω
    rw [P.like_succ i] at h3
    calc _ ≤ P.like q i.val ξ ω * (1 + P.gain i ξ * sign (ξ i) * q (P.site i) ω) * g i.val ξ ω :=
          mul_le_mul_of_nonneg_left (h1 _ ξ ω) h3.le
      _ = _ := by ring

section Mean

variable (hq : Regular q μ) (hG : ∀ ξ ω, 0 ≤ G ξ ω) (hG' : ∀ ξ, Integrable (G ξ) μ)
  {g : ℕ → Record K → Ω → ℝ} (hg : ∀ k ω, Known k fun ξ => g k ξ ω)
  (hg' : ∀ k ξ, Integrable (g k ξ) μ) (h1 : ∀ k ξ ω, g (k+1) ξ ω ≤ g k ξ ω)
  (h2 : ∀ k ξ ω, G ξ ω ≤ g k ξ ω)

include hq hG' in
theorem Protocol.integral_part {F : Ω → ℝ} (hF : AEStronglyMeasurable F μ) {B : ℝ}
    (hB : ∀ ω, |F ω| ≤ B) (k : ℕ) (ξ : Record K) : ∫ ω, P.part q G k ξ ω * F ω ∂μ =
      (∑ ξ' ∈ block k ξ, ∫ ω, G ξ' ω * F ω * P.like q K ξ' ω ∂μ) / #(block k ξ) := by
  have h3 (ξ' : Record K) : Integrable (fun ω => G ξ' ω * F ω) μ :=
    (hG' ξ').mul_bdd hF (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB ω)
  rw [← integral_finsetSum _ fun ξ' _ => P.integrable_mul hq K ξ' (h3 ξ'), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [part]
  rw [div_mul_eq_mul_div, sum_mul]
  exact congrArg (· / _) (sum_congr rfl fun ξ' _ => by ring)

/-- The mean of the walk is the kept posterior mean. -/
theorem Protocol.walk_mean {F : Ω → ℝ} (hF : AEStronglyMeasurable F μ) {B : ℝ}
    (hB : ∀ ω, |F ω| ≤ B) (hp : ∑ ξ' ∈ block k ξ, P.mass q μ K ξ' ≠ 0) :
    (P.walk hq hG hG' g hg hg' h1 h2).mean k ξ F = P.kept q μ G k (fun _ => F) ξ := by
  have h3 : (#(block k ξ) : ℝ) ≠ 0 := by exact_mod_cast card_block_pos.ne'
  have h4 := P.integral_part hq hG' hF hB k ξ
  have h5 := P.integral_part (F := fun _ => 1) hq hG' aestronglyMeasurable_const
    (fun _ => (abs_one).le) k ξ
  simp only [mul_one] at h5
  rw [Ladder.Walk.mean, Ladder.Walk.mass, Protocol.kept, P.cond_eq, P.cond_eq]
  change (∫ ω, P.part q G k ξ ω * F ω ∂μ) / (∫ ω, P.part q G k ξ ω ∂μ) = _
  rw [h4, h5, div_div_div_cancel_right₀ h3, div_div_div_cancel_right₀ hp]

/-- The wide mean of the walk is the mean with the weight, over the probability of being kept. -/
theorem Protocol.walk_wide [IsProbabilityMeasure μ] (hk : k ≤ K) {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F μ) {B : ℝ} (hB : ∀ ω, |F ω| ≤ B) :
    (P.walk hq hG hG' g hg hg' h1 h2).wide k ξ F =
      P.cond q μ k (fun ξ' ω => g k ξ' ω * F ω) ξ / P.cond q μ k G ξ := by
  have h3 : (#(block k ξ) : ℝ) ≠ 0 := by exact_mod_cast card_block_pos.ne'
  have h5 := P.integral_part (F := fun _ => 1) hq hG' aestronglyMeasurable_const
    (fun _ => (abs_one).le) k ξ
  simp only [mul_one] at h5
  have h6 := (P.mass_pos hq k ξ).ne'
  have h7 : P.cond q μ k (fun ξ' ω => g k ξ' ω * F ω) ξ =
      (∫ ω, g k ξ ω * F ω * P.like q k ξ ω ∂μ) / P.mass q μ k ξ :=
    P.cond_known hq hk (fun ω => (hg k ω).comp (· * F ω)) fun ξ' =>
      (hg' k ξ').mul_bdd hF (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB ω)
  rw [Ladder.Walk.wide, Ladder.Walk.mass, h7, P.cond_eq, P.sum_mass hq hk]
  change (∫ ω, P.like q k ξ ω * g k ξ ω * F ω ∂μ) / (∫ ω, P.part q G k ξ ω ∂μ) = _
  rw [h5]
  have h8 : ∫ ω, P.like q k ξ ω * g k ξ ω * F ω ∂μ = ∫ ω, g k ξ ω * F ω * P.like q k ξ ω ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω => by ring)
  rw [h8]
  field_simp

end Mean

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
