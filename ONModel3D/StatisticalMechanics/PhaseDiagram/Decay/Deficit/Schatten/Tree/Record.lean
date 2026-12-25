module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Moment

/-! The records of a protocol of binary reports form a finite tree, on which every
cell keeps a quarter of the mass of its parent. See non-gaussianity/positive/active.md,
the clocks, and positive/dominance.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Record K}

omit [IsProbabilityMeasure μ] in
theorem Protocol.law_one (ξ : Record K) :
    P.law q μ (fun _ _ => 1) ξ = P.mass q μ K ξ / 2 ^ K := by
  simp only [Protocol.law, Protocol.mass, one_mul]

/-- The tree of the records with the law of the reports. -/
def Protocol.tree (P : Protocol V K) (hq : Regular q μ) : Schatten.Tree (Record K) where
  weight := P.law q μ fun _ _ => 1
  pos ξ := by rw [P.law_one]; exact div_pos (P.mass_pos hq K ξ) (by positivity)
  total := by
    have h := P.mean_law (q := q) (μ := μ) fun _ => 1
    simp only [mul_one] at h
    rw [← h, Protocol.mean, P.total_eq hq _ default, P.cond_const hq]
  same := Same
  equiv k := ⟨Same.refl k, Same.symm, Same.trans⟩
  anti h _ _ := Same.mono h

theorem Protocol.tree_mean (hq : Regular q μ) (X : Record K → ℝ) :
    (P.tree hq).mean X = P.mean q μ X := (P.mean_law X).symm

theorem Protocol.tree_mass (hq : Regular q μ) (k : ℕ) (ξ : Record K) :
    (P.tree hq).mass k ξ = ∑ ξ' ∈ block k ξ, P.law q μ (fun _ _ => 1) ξ' := rfl

theorem Protocol.tree_known {A : Type} (hq : Regular q μ) (k : ℕ) (X : Record K → A) :
    (P.tree hq).Known k X ↔ Known k X := Iff.rfl

theorem Protocol.tree_cond (hq : Regular q μ) (k : ℕ) (X : Record K → ℝ) (ξ : Record K) :
    (P.tree hq).cond k X ξ = P.cond q μ k (fun ξ _ => X ξ) ξ := by
  have h := P.sum_law_mul (G := fun _ _ => 1) hq k X ξ
  simp only [one_mul] at h
  have h1 := (P.tree hq).mass_pos k ξ
  change ((P.tree hq).mass k ξ)⁻¹ * ∑ ξ' ∈ block k ξ, P.law q μ (fun _ _ => 1) ξ' * X ξ' = _
  rw [h, ← P.tree_mass hq, mul_comm _ ((P.tree hq).mass k ξ), inv_mul_cancel_left₀ h1.ne']

theorem Protocol.tree_moment (hq : Regular q μ) (p : ℝ) (X : Record K → ℝ) :
    (P.tree hq).moment p X = P.norm q μ p X := by
  rw [Schatten.Tree.moment, P.tree_mean, Protocol.norm]

/-- The mass of the next cell is the conditional probability of the next report. -/
theorem Protocol.tree_mass_succ (hq : Regular q μ) (i : Fin K) (ξ : Record K) :
    (P.tree hq).mass (i.val+1) ξ = (1 + P.gain i ξ * sign (ξ i) * P.signal q μ i ξ) / 2 *
      (P.tree hq).mass i.val ξ := by
  have h1 : (P.tree hq).mass (i.val+1) ξ = ∑ ξ' ∈ block i.val ξ,
      P.law q μ (fun _ _ => 1) ξ' * ((1 + sign (ξ' i) * sign (ξ i)) / 2) := by
    rw [P.tree_mass]
    have hsub : block (i.val+1) ξ ⊆ block i.val ξ := fun ξ' h =>
      mem_block.mpr ((mem_block.mp h).mono (Nat.le_succ _))
    rw [← sum_subset hsub fun ξ' h h' => ?_]
    · refine sum_congr rfl fun ξ' h => ?_
      rw [← mem_block.mp h i (Nat.lt_succ_self _), sign_mul_self]
      norm_num
    · have h2 : ξ i ≠ ξ' i := fun h3 => h' (mem_block.mpr fun l hl => by
        rcases (Nat.lt_succ_iff.mp hl).lt_or_eq with h4 | h4
        · exact mem_block.mp h l h4
        · rw [Fin.ext h4]; exact h3)
      have h3 : ξ' i = !ξ i := by
        cases h4 : ξ i <;> cases h5 : ξ' i <;> simp_all
      rw [h3, sign_not, neg_mul, sign_mul_self]
      norm_num
  have h2 := P.cond_report hq i (R := fun s _ => (1 + s * sign (ξ i)) / 2) (ξ := ξ)
    fun s => known_const _
  have h3 := P.sum_law_mul (G := fun _ _ => 1) hq i.val
    (fun ξ' => (1 + sign (ξ' i) * sign (ξ i)) / 2) ξ
  simp only [one_mul] at h3 h2
  rw [h1, h3, h2, ← P.tree_mass hq]
  congr 1
  rcases sign_eq (ξ i) with h | h <;> rw [h] <;> ring

/-- Every cell keeps a quarter of the mass of its parent. -/
theorem Protocol.tree_regular (hq : Regular q μ) : (P.tree hq).Regular (1/4) := fun k ξ => by
  have h0 := ((P.tree hq).mass_pos k ξ).le
  rcases lt_or_ge k K with hk | hk
  · rw [P.tree_mass_succ hq ⟨k,hk⟩]
    refine mul_le_mul_of_nonneg_right ?_ h0
    have h1 := (factor_mem (P.nonneg ⟨k,hk⟩ ξ) (P.le_half ⟨k,hk⟩ ξ)
      (P.abs_signal_le hq ⟨k,hk⟩ ξ) (ξ ⟨k,hk⟩)).1
    linarith
  · have h1 : (P.tree hq).mass (k+1) ξ = (P.tree hq).mass k ξ := by
      rw [P.tree_mass, P.tree_mass, block_of_le hk, block_of_le (hk.trans (Nat.le_succ k))]
    rw [h1]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
