module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Before
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Small

/-! Uniform bounds on individual pair entries at fixed volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Ladder Finset Table.Partition Table.Partition.Series


open Report (Record)
open Ladder.Walk (Entry mean_abs_le mean_one moments)

theorem pair_order (r s : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {Q : V → Ω → ℝ} (k : ℕ) (ξ : Record K), (∀ x, Walk.Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ 1) →
        T.mass k ξ ≠ 0 → T.wide k ξ (fun _ => 1) ≤ 2 →
        ∀ (x : Fin r → V) (y : Fin s → V), |T.pairTable Q k ξ ⟨r,x⟩ ⟨s,y⟩| ≤ C := by
  let J := Fin r ⊕ Fin s
  let M : ℝ := Fintype.card (Finset J) * (1:ℝ) ^ Fintype.card J
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Fintype.card_pos) (one_le_pow₀ le_rfl)
  obtain ⟨C,hC,h⟩ := exists_removal_bound (J := J) M hM
  refine ⟨C*(M*2),by positivity,fun {Ω V} _ {μ K} T {Q} k ξ hQ hQ₁ hm hw x y => ?_⟩
  let f : J → Ω → ℝ := Sum.elim (Q ∘ x) (Q ∘ y)
  have hf : ∀ i, Walk.Tame μ (f i) := by rintro (i|i) <;> exact hQ _
  have hf₁ : ∀ i ω, |f i ω| ≤ 1 := by rintro (i|i) ω <;> exact hQ₁ _ _
  have h₁ := mean_one hm
  have h₂ : ell (moments (T.mean k ξ) (fun _ => 1) f) ≤ M := by
    refine (mean_abs_le le_rfl (Walk.Tame.const 1) hf hf₁ (T.density_integrable k ξ)
      (T.density_nonneg k ξ) (T.mass_nonneg k ξ)).trans_eq ?_
    simp only [abs_one]
    exact (congrArg (M * ·) h₁).trans (mul_one M)
  have h₃ : ell (moments (T.wide k ξ) (fun _ => 1) f) ≤ M*2 := by
    refine (mean_abs_le le_rfl (Walk.Tame.const 1) hf hf₁ (T.shadow_integrable k ξ)
      (T.shadow_nonneg k ξ) (T.mass_nonneg k ξ)).trans ?_
    simp only [abs_one]
    exact mul_le_mul_of_nonneg_left hw (zero_le_one.trans hM)
  rw [Walk.pairTable,Walk.reading,Walk.reading,← T.double_univ k ξ hQ x y]
  exact (abs_le_ell _ _).trans ((ell_mul_le _ _).trans
    (mul_le_mul ((h _ h₂).2 Pure) h₃ (ell_nonneg _) (zero_le_one.trans hC)))

def FiniteBound (J : ℕ) (C : ℝ) : Prop :=
  ∀ {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {Q : V → Ω → ℝ} (k : ℕ) (ξ : Record K), (∀ x, Walk.Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ 1) →
        T.mass k ξ ≠ 0 → T.wide k ξ (fun _ => 1) ≤ 2 →
        ∀ a b : Entry V, a.1 ≤ J+1 → b.1 ≤ J → |T.pairTable Q k ξ a b| ≤ C

theorem pair_uniform (J : ℕ) : ∃ C, 0 ≤ C ∧ FiniteBound J C := by
  choose C hC h using pair_order
  let D (a : Fin (J+2) × Fin (J+1)) := C a.1.val a.2.val
  refine ⟨∑ a, D a,sum_nonneg fun a _ => hC _ _,
    fun {Ω V} _ {μ K} T {Q} k ξ hQ hQ₁ hm hw a b ha hb => ?_⟩
  exact (h _ _ T k ξ hQ hQ₁ hm hw a.2 b.2).trans (single_le_sum (f := D)
    (fun _ _ => hC _ _) (mem_univ (⟨_,Nat.lt_succ_of_le ha⟩,⟨_,Nat.lt_succ_of_le hb⟩)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
