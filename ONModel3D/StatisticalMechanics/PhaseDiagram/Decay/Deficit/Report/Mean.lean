module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-! Conditional means of a protocol: the posterior law, linearity, monotonicity, known
factors, the tower property and the Cauchy inequality. The readings may use the whole
record. See non-gaussianity/positive/active.md, the clocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k l : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ : Record K} {Φ Ψ : Record K → Ω → ℝ}

theorem block_eq_of_block (hkl : k ≤ l) {f g : Record K → ℝ}
    (h : ∀ ξ, ∑ ξ' ∈ block l ξ, f ξ' = ∑ ξ' ∈ block l ξ, g ξ') (ξ : Record K) :
    ∑ ξ' ∈ block k ξ, f ξ' = ∑ ξ' ∈ block k ξ, g ξ' :=
  le_antisymm (block_le_of_block hkl (fun ξ => (h ξ).le) ξ)
    (block_le_of_block hkl (fun ξ => (h ξ).ge) ξ)

theorem Protocol.cond_eq (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ)
    (Φ : Record K → Ω → ℝ) (ξ : Record K) : P.cond q μ k Φ ξ =
      (∑ ξ' ∈ block k ξ, ∫ ω, Φ ξ' ω * P.like q K ξ' ω ∂μ) /
        ∑ ξ' ∈ block k ξ, P.mass q μ K ξ' := rfl

theorem Protocol.known_cond : Known k (P.cond q μ k Φ) := fun ξ ξ' h => by
  rw [P.cond_eq, P.cond_eq, block_congr h]

theorem block_of_le (hk : K ≤ k) (ξ : Record K) : block k ξ = block K ξ := by
  ext ξ'
  simp only [mem_block]
  exact ⟨Same.mono hk, fun h => same_top h ▸ Same.refl k ξ⟩

omit [MeasurableSpace Ω] in
theorem Protocol.like_of_le (hk : K ≤ k) : P.like q k = P.like q K := by
  have h : Finset.univ.filter (fun l : Fin K => l.val < k) =
      Finset.univ.filter fun l : Fin K => l.val < K :=
    Finset.filter_congr fun l _ => ⟨fun _ => l.isLt, fun h => h.trans_le hk⟩
  funext ξ ω
  exact Finset.prod_congr h fun _ _ => rfl

theorem Protocol.cond_of_le (hk : K ≤ k) : P.cond q μ k Φ ξ = P.cond q μ K Φ ξ := by
  rw [P.cond_eq, P.cond_eq, block_of_le hk]

theorem Protocol.cond_congr (h : ∀ ξ' ∈ block k ξ, ∀ ω, Φ ξ' ω = Ψ ξ' ω) :
    P.cond q μ k Φ ξ = P.cond q μ k Ψ ξ := by
  rw [P.cond_eq, P.cond_eq]
  exact congrArg (· / _) (Finset.sum_congr rfl fun ξ' h' =>
    integral_congr_ae (ae_of_all _ fun ω => by simp only [h ξ' h' ω]))

/-- A factor known at the time of the conditional mean. -/
theorem Protocol.cond_mul {X : Record K → ℝ} (hX : Known k X) :
    P.cond q μ k (fun ξ ω => X ξ * Φ ξ ω) ξ = X ξ * P.cond q μ k Φ ξ := by
  rw [P.cond_eq, P.cond_eq, ← mul_div_assoc, Finset.mul_sum]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ξ' h => ?_)
  simp only [mul_assoc]
  rw [integral_const_mul, hX _ _ (mem_block.mp h)]

theorem Protocol.cond_smul (c : ℝ) :
    P.cond q μ k (fun ξ ω => c * Φ ξ ω) ξ = c * P.cond q μ k Φ ξ :=
  P.cond_mul (known_const c)

theorem Protocol.cond_add (hq : Regular q μ) (hΦ : ∀ ξ, Integrable (Φ ξ) μ)
    (hΨ : ∀ ξ, Integrable (Ψ ξ) μ) : P.cond q μ k (fun ξ ω => Φ ξ ω + Ψ ξ ω) ξ =
      P.cond q μ k Φ ξ + P.cond q μ k Ψ ξ := by
  simp only [P.cond_eq]
  rw [← add_div, ← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ξ' _ => ?_)
  simp only [add_mul]
  exact integral_add (P.integrable_mul hq K ξ' (hΦ ξ')) (P.integrable_mul hq K ξ' (hΨ ξ'))

theorem Protocol.cond_sub (hq : Regular q μ) (hΦ : ∀ ξ, Integrable (Φ ξ) μ)
    (hΨ : ∀ ξ, Integrable (Ψ ξ) μ) : P.cond q μ k (fun ξ ω => Φ ξ ω - Ψ ξ ω) ξ =
      P.cond q μ k Φ ξ - P.cond q μ k Ψ ξ := by
  have h := P.cond_add (k := k) (ξ := ξ) hq hΦ fun ξ => (hΨ ξ).const_mul (-1)
  rw [P.cond_smul] at h
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

theorem Protocol.cond_sum (hq : Regular q μ) {ι : Type} (s : Finset ι)
    {Φ : ι → Record K → Ω → ℝ} (hΦ : ∀ i ∈ s, ∀ ξ, Integrable (Φ i ξ) μ) :
    P.cond q μ k (fun ξ ω => ∑ i ∈ s, Φ i ξ ω) ξ = ∑ i ∈ s, P.cond q μ k (Φ i) ξ := by
  simp only [P.cond_eq]
  rw [← Finset.sum_div, Finset.sum_comm]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ξ' _ => ?_)
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ fun i hi => P.integrable_mul hq K ξ' (hΦ i hi ξ')

variable [IsProbabilityMeasure μ]

theorem Protocol.sum_mass_pos (hq : Regular q μ) (k : ℕ) (ξ : Record K) :
    0 < ∑ ξ' ∈ block k ξ, P.mass q μ K ξ' :=
  Finset.sum_pos (fun ξ' _ => P.mass_pos hq K ξ') ⟨ξ, self_mem_block⟩

theorem Protocol.cond_nonneg (hq : Regular q μ) (h : ∀ ξ ω, 0 ≤ Φ ξ ω) :
    0 ≤ P.cond q μ k Φ ξ := div_nonneg (Finset.sum_nonneg fun ξ' _ => integral_nonneg fun ω =>
  mul_nonneg (h ξ' ω) (P.like_pos hq K ξ' ω).le) (P.sum_mass_pos hq k ξ).le

theorem Protocol.cond_mono (hq : Regular q μ) (hΦ : ∀ ξ, Integrable (Φ ξ) μ)
    (hΨ : ∀ ξ, Integrable (Ψ ξ) μ) (h : ∀ ξ ω, Φ ξ ω ≤ Ψ ξ ω) :
    P.cond q μ k Φ ξ ≤ P.cond q μ k Ψ ξ := by
  rw [← sub_nonneg, ← P.cond_sub hq hΨ hΦ]
  exact P.cond_nonneg hq fun ξ ω => sub_nonneg.mpr (h ξ ω)

theorem Protocol.cond_record (hq : Regular q μ) {X : Record K → ℝ} (hX : Known k X) :
    P.cond q μ k (fun ξ _ => X ξ) ξ = X ξ := by
  have h := P.cond_mul (q := q) (μ := μ) (ξ := ξ) (Φ := fun _ _ => 1) hX
  simp only [mul_one] at h
  rw [h, P.cond_eq]
  simp only [one_mul]
  exact mul_right_eq_self₀.mpr (Or.inl (div_self (P.sum_mass_pos hq k ξ).ne'))

theorem Protocol.cond_const (hq : Regular q μ) (c : ℝ) : P.cond q μ k (fun _ _ => c) ξ = c :=
  P.cond_record hq (known_const c)

theorem Protocol.cond_le (hq : Regular q μ) (hΦ : ∀ ξ, Integrable (Φ ξ) μ) {c : ℝ}
    (h : ∀ ξ ω, Φ ξ ω ≤ c) : P.cond q μ k Φ ξ ≤ c :=
  (P.cond_mono hq hΦ (fun _ => integrable_const c) h).trans_eq (P.cond_const hq c)

theorem Protocol.abs_cond_le (hq : Regular q μ) (hΦ : ∀ ξ, Integrable (Φ ξ) μ) :
    |P.cond q μ k Φ ξ| ≤ P.cond q μ k (fun ξ ω => |Φ ξ ω|) ξ := by
  rw [abs_le, ← neg_one_mul, ← P.cond_smul]
  exact ⟨P.cond_mono hq (fun ξ => (hΦ ξ).abs.const_mul _) hΦ fun ξ ω => by
    linarith [neg_abs_le (Φ ξ ω)], P.cond_mono hq hΦ (fun ξ => (hΦ ξ).abs) fun _ _ => le_abs_self _⟩

/-- The conditional mean of a reading known at its time is a mean of the posterior law. -/
theorem Protocol.cond_known (hq : Regular q μ) (hk : k ≤ K) (hΦ : ∀ ω, Known k fun ξ => Φ ξ ω)
    (hi : ∀ ξ, Integrable (Φ ξ) μ) :
    P.cond q μ k Φ ξ = (∫ ω, Φ ξ ω * P.like q k ξ ω ∂μ) / P.mass q μ k ξ := by
  rw [P.cond_eq, P.sum_mass hq hk, P.sum_integral hq le_rfl hk hΦ hi]
  have h : ∑ ξ' ∈ block k ξ, ∫ ω, Φ ξ' ω * P.like q k ξ' ω ∂μ =
      #(block k ξ) • ∫ ω, Φ ξ ω * P.like q k ξ ω ∂μ :=
    Finset.sum_eq_card_nsmul fun ξ' h' => integral_congr_ae (ae_of_all _ fun ω => by
      have h1 := (mem_block.mp h').symm
      simp only [P.known_like ω ξ' ξ h1, hΦ ω ξ' ξ h1])
  rw [h, nsmul_eq_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast card_block_pos.ne')

/-- The posterior mean of a function of the configuration, at any time. -/
theorem Protocol.cond_posterior (hq : Regular q μ) {F : Ω → ℝ} (hF : Integrable F μ) (k : ℕ)
    (ξ : Record K) : P.cond q μ k (fun _ => F) ξ =
      (∫ ω, F ω * P.like q k ξ ω ∂μ) / P.mass q μ k ξ := by
  rcases le_total k K with hk | hk
  · exact P.cond_known hq hk (fun ω => known_const (F ω)) fun _ => hF
  · rw [P.cond_of_le hk, P.cond_known hq le_rfl (fun ω => known_const (F ω)) fun _ => hF,
      Protocol.mass, Protocol.mass, P.like_of_le hk]

/-- The tower property with a known factor. -/
theorem Protocol.cond_tower (hq : Regular q μ) (hkl : k ≤ l) {X : Record K → ℝ}
    (hX : Known l X) : P.cond q μ k (fun ξ _ => X ξ * P.cond q μ l Φ ξ) ξ =
      P.cond q μ k (fun ξ ω => X ξ * Φ ξ ω) ξ := by
  rw [P.cond_eq, P.cond_eq]
  refine congrArg (· / _) (block_eq_of_block hkl (fun η => ?_) ξ)
  have h := P.cond_mul (q := q) (μ := μ) (ξ := η) (Φ := Φ) hX
  have h' := Protocol.cond_record (P := P) (ξ := η) hq (hX.comp₂ (P.known_cond (q := q) (μ := μ)
    (Φ := Φ)) (· * ·))
  rw [P.cond_eq, div_eq_iff (P.sum_mass_pos hq l η).ne'] at h h'
  rw [h, h']

theorem Protocol.cond_cond (hq : Regular q μ) (hkl : k ≤ l) :
    P.cond q μ k (fun ξ _ => P.cond q μ l Φ ξ) ξ = P.cond q μ k Φ ξ := by
  simpa only [one_mul] using P.cond_tower (Φ := Φ) (ξ := ξ) hq hkl (known_const (1:ℝ))

/-- The mean is the conditional mean without any report. -/
theorem Protocol.total_eq (hq : Regular q μ) (Φ : Record K → Ω → ℝ) (ξ : Record K) :
    P.total q μ Φ = P.cond q μ 0 Φ ξ := by
  rw [P.cond_eq, P.sum_mass hq (Nat.zero_le K), block_zero, P.mass_zero, mul_one]
  simp [Protocol.total]

/-- The Cauchy inequality for conditional means. -/
theorem Protocol.cond_mul_sq_le (hq : Regular q μ) (hΦ : ∀ ξ, Integrable (fun ω => Φ ξ ω ^ 2) μ)
    (hΨ : ∀ ξ, Integrable (fun ω => Ψ ξ ω ^ 2) μ)
    (hi : ∀ ξ, Integrable (fun ω => Φ ξ ω * Ψ ξ ω) μ) :
    P.cond q μ k (fun ξ ω => Φ ξ ω * Ψ ξ ω) ξ ^ 2 ≤
      P.cond q μ k (fun ξ ω => Φ ξ ω ^ 2) ξ * P.cond q μ k (fun ξ ω => Ψ ξ ω ^ 2) ξ := by
  have h (t : ℝ) : 0 ≤ P.cond q μ k (fun ξ ω => Φ ξ ω ^ 2) ξ * (t * t) +
      2 * P.cond q μ k (fun ξ ω => Φ ξ ω * Ψ ξ ω) ξ * t +
        P.cond q μ k (fun ξ ω => Ψ ξ ω ^ 2) ξ := by
    have h1 := P.cond_nonneg (k := k) (ξ := ξ) (Φ := fun ξ ω => (t * Φ ξ ω + Ψ ξ ω) ^ 2) hq
      fun _ _ => sq_nonneg _
    have h2 : (fun ξ ω => (t * Φ ξ ω + Ψ ξ ω) ^ 2) = fun ξ ω =>
        (t * t * Φ ξ ω ^ 2 + 2 * t * (Φ ξ ω * Ψ ξ ω)) + Ψ ξ ω ^ 2 := by
      funext ξ ω
      ring
    rw [h2, P.cond_add (Φ := fun ξ ω => t * t * Φ ξ ω ^ 2 + 2 * t * (Φ ξ ω * Ψ ξ ω)) hq
        (fun ξ => ((hΦ ξ).const_mul _).add ((hi ξ).const_mul _)) hΨ,
      P.cond_add hq (fun ξ => (hΦ ξ).const_mul _) (fun ξ => (hi ξ).const_mul _), P.cond_smul,
      P.cond_smul] at h1
    linarith
  have h3 := discrim_le_zero h
  rw [discrim] at h3
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
