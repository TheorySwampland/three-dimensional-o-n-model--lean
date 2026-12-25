module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Screen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Mean

/-! The conditional mean given the whole configuration and the first reports, a
martingale for every configuration, and the weak maximal inequality on the tree of reports.
See the kept process in non-gaussianity/positive/companion.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω : Type} {K k l : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {ξ : Record K} {ω : Ω}
  {Φ Ψ : Record K → Ω → ℝ}

open scoped Classical in
/-- The weak maximal inequality on the tree for a nonnegative martingale closed by `X`. -/
theorem weak_maximal {w X : Record K → ℝ} {M : ℕ → Record K → ℝ} {t : ℝ} (hw : ∀ ξ, 0 ≤ w ξ)
    (hX : ∀ ξ, 0 ≤ X ξ) (hM : ∀ k, Known k (M k))
    (h : ∀ k ≤ K, ∀ ξ, ∑ ξ' ∈ block k ξ, w ξ' * M k ξ' = ∑ ξ' ∈ block k ξ, w ξ' * X ξ') :
    t * ∑ ξ with ∃ r ≤ K, t ≤ M r ξ, w ξ ≤ ∑ ξ, w ξ * X ξ := by
  let hit (r : ℕ) (ξ : Record K) : Prop := t ≤ M r ξ ∧ ∀ r' < r, ¬ t ≤ M r' ξ
  have h1 (r : ℕ) : Known r (hit r) := fun ξ ξ' hs => propext <| by
    have h2 : ∀ r' ≤ r, M r' ξ = M r' ξ' := fun r' hr => hM r' ξ ξ' (hs.mono hr)
    simp only [hit, h2 r le_rfl]
    exact and_congr_right fun _ => forall₂_congr fun r' hr => by rw [h2 r' hr.le]
  have h3 (ξ : Record K) : (if ∃ r ≤ K, t ≤ M r ξ then w ξ else 0) =
      ∑ r ∈ range (K+1), if hit r ξ then w ξ else 0 := by
    split_ifs with he
    · obtain ⟨r, hr, hr'⟩ := he
      have hf : ∃ r, t ≤ M r ξ := ⟨r, hr'⟩
      have h4 : Nat.find hf ≤ r := Nat.find_min' hf hr'
      rw [Finset.sum_eq_single_of_mem (Nat.find hf) (mem_range.mpr (by omega))]
      · exact (ite_eq_left ⟨Nat.find_spec hf, fun r' h => Nat.find_min hf h⟩).symm
      · intro r' _ hne
        refine ite_eq_right fun h' => ?_
        rcases lt_trichotomy r' (Nat.find hf) with h5 | h5 | h5
        · exact Nat.find_min hf h5 h'.1
        · exact hne h5
        · exact h'.2 _ h5 (Nat.find_spec hf)
    · refine (Finset.sum_eq_zero fun r hr => ite_eq_right fun h' => he ?_).symm
      exact ⟨r, Nat.lt_succ_iff.mp (mem_range.mp hr), h'.1⟩
  rw [Finset.sum_filter, Finset.sum_congr rfl fun ξ _ => h3 ξ, Finset.sum_comm, Finset.mul_sum]
  have h5 : ∀ r ∈ range (K+1), t * ∑ ξ, (if hit r ξ then w ξ else 0) ≤
      ∑ ξ, if hit r ξ then w ξ * X ξ else 0 := fun r hr => by
    have h6 : ∑ ξ, (if hit r ξ then w ξ * M r ξ else 0) =
        ∑ ξ, if hit r ξ then w ξ * X ξ else 0 := by
      refine sum_eq_of_block (k := r) fun ξ => ?_
      have h7 (Y : Record K → ℝ) : ∑ ξ' ∈ block r ξ, (if hit r ξ' then w ξ' * Y ξ' else 0) =
          if hit r ξ then ∑ ξ' ∈ block r ξ, w ξ' * Y ξ' else 0 := by
        have h8 : ∀ ξ' ∈ block r ξ, (if hit r ξ' then w ξ' * Y ξ' else 0) =
            if hit r ξ then w ξ' * Y ξ' else 0 := fun ξ' h' =>
          ite_congr (h1 r _ _ (mem_block.mp h')).symm (fun _ => rfl) fun _ => rfl
        rw [Finset.sum_congr rfl h8]
        split_ifs
        · rfl
        · exact Finset.sum_const_zero
      rw [h7, h7, h r (Nat.lt_succ_iff.mp (mem_range.mp hr))]
    rw [← h6, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    split_ifs with h'
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h'.1 (hw ξ)
    · rw [mul_zero]
  refine (Finset.sum_le_sum h5).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ξ _ => ?_
  have h8 := h3 ξ
  have h9 : ∑ r ∈ range (K+1), (if hit r ξ then w ξ * X ξ else 0) =
      (∑ r ∈ range (K+1), if hit r ξ then w ξ else 0) * X ξ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  rw [h9, ← h8]
  refine mul_le_mul_of_nonneg_right ?_ (hX ξ)
  split_ifs
  · exact le_rfl
  · exact hw ξ

theorem known_ahead (P : Protocol V K) (q : V → Ω → ℝ) (Φ : Record K → Ω → ℝ) (ω : Ω) :
    Known k fun ξ => P.ahead q k Φ ξ ω := fun ξ ξ' h => by
  simp only [Protocol.ahead, block_congr h]

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem sum_like_pos (hq : Regular q μ) (k : ℕ) (ξ : Record K) (ω : Ω) :
    0 < ∑ ξ' ∈ block k ξ, P.like q K ξ' ω :=
  Finset.sum_pos (fun ξ' _ => P.like_pos hq K ξ' ω) ⟨ξ, self_mem_block⟩

theorem ahead_mul_sum (hq : Regular q μ) (k : ℕ) (Φ : Record K → Ω → ℝ) (ξ : Record K) (ω : Ω) :
    ∑ ξ' ∈ block k ξ, P.ahead q k Φ ξ' ω * P.like q K ξ' ω =
      ∑ ξ' ∈ block k ξ, Φ ξ' ω * P.like q K ξ' ω := by
  have h1 : ∀ ξ' ∈ block k ξ, P.ahead q k Φ ξ' ω * P.like q K ξ' ω =
      P.ahead q k Φ ξ ω * P.like q K ξ' ω := fun ξ' h' =>
    congrArg (· * _) (known_ahead P q Φ ω _ _ (mem_block.mp h')).symm
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  exact div_mul_cancel₀ _ (sum_like_pos hq k ξ ω).ne'

theorem ahead_known (hq : Regular q μ) (h : Known k fun ξ => Φ ξ ω) :
    P.ahead q k Φ ξ ω = Φ ξ ω := by
  have h1 : ∑ ξ' ∈ block k ξ, Φ ξ' ω * P.like q K ξ' ω =
      Φ ξ ω * ∑ ξ' ∈ block k ξ, P.like q K ξ' ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ' h' => congrArg (· * _) (h _ _ (mem_block.mp h')).symm
  rw [Protocol.ahead, h1, mul_div_cancel_right₀ _ (sum_like_pos hq k ξ ω).ne']

theorem ahead_nonneg (hq : Regular q μ) (h : ∀ ξ, 0 ≤ Φ ξ ω) : 0 ≤ P.ahead q k Φ ξ ω :=
  div_nonneg (Finset.sum_nonneg fun ξ' _ => mul_nonneg (h ξ') (P.like_pos hq K ξ' ω).le)
    (sum_like_pos hq k ξ ω).le

theorem ahead_le_one (hq : Regular q μ) (h : ∀ ξ, Φ ξ ω ≤ 1) : P.ahead q k Φ ξ ω ≤ 1 :=
  (div_le_one (sum_like_pos hq k ξ ω)).mpr (Finset.sum_le_sum fun ξ' _ =>
    mul_le_of_le_one_left (P.like_pos hq K ξ' ω).le (h ξ'))

theorem ahead_one_sub (hq : Regular q μ) :
    P.ahead q k (fun ξ ω => 1 - Φ ξ ω) ξ ω = 1 - P.ahead q k Φ ξ ω := by
  rw [Protocol.ahead, Protocol.ahead, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib,
    div_eq_one_iff_eq (sum_like_pos hq k ξ ω).ne']
  exact Finset.sum_congr rfl fun ξ' _ => by ring

theorem ahead_measurable (hq : Regular q μ) (h : ∀ ξ, AEStronglyMeasurable (Φ ξ) μ) (k : ℕ)
    (ξ : Record K) : AEStronglyMeasurable (P.ahead q k Φ ξ) μ := by
  unfold Protocol.ahead
  exact (Finset.aestronglyMeasurable_fun_sum _ fun ξ' _ =>
    (h ξ').mul (P.like_measurable hq K ξ')).div₀
      (Finset.aestronglyMeasurable_fun_sum _ fun ξ' _ => P.like_measurable hq K ξ')

/-- A reading may be replaced by its mean over the later reports against every quantity known
at the time. -/
theorem cond_ahead (hq : Regular q μ) (hΨ : ∀ ω, Known k fun ξ => Ψ ξ ω)
    (h : ∀ ξ, Integrable (fun ω => Φ ξ ω * Ψ ξ ω) μ)
    (h' : ∀ ξ, Integrable (fun ω => P.ahead q k Φ ξ ω * Ψ ξ ω) μ) :
    P.cond q μ k (fun ξ ω => P.ahead q k Φ ξ ω * Ψ ξ ω) ξ =
      P.cond q μ k (fun ξ ω => Φ ξ ω * Ψ ξ ω) ξ := by
  rw [P.cond_eq, P.cond_eq, ← integral_finsetSum _ fun ξ' _ => P.integrable_mul hq K ξ' (h ξ'),
    ← integral_finsetSum _ fun ξ' _ => P.integrable_mul hq K ξ' (h' ξ')]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun ω => ?_))
  have h1 (Y : Record K → Ω → ℝ) : ∑ ξ' ∈ block k ξ, Y ξ' ω * Ψ ξ' ω * P.like q K ξ' ω =
      Ψ ξ ω * ∑ ξ' ∈ block k ξ, Y ξ' ω * P.like q K ξ' ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ' hs => ?_
    have h2 : Ψ ξ ω = Ψ ξ' ω := hΨ ω _ _ (mem_block.mp hs)
    rw [h2]
    ring
  simp only [h1, ahead_mul_sum hq]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
