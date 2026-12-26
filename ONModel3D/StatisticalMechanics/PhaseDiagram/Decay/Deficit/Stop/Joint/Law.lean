module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Clock
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Match
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Law

/-! Comparison between the stopped law and the original law at the common stopping time,
positive/single.md and positive/active.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset
open Ladder Report

variable {K : ℕ}

/-- The weights can be compared separately on each cell ending at the stopping time. -/
theorem sum_at_le {τ : Record K → ℕ} (ht : ∀ ξ, τ ξ ≤ K)
    (hk : ∀ k, Known k fun ξ => τ ξ = k) {w w' X : Record K → ℝ} (hX : At τ X)
    (h0 : ∀ ξ, 0 ≤ X ξ)
    (hw : ∀ k ξ, τ ξ = k → ∑ η ∈ block k ξ, w η ≤ ∑ η ∈ block k ξ, w' η) :
    ∑ ξ, w ξ * X ξ ≤ ∑ ξ, w' ξ * X ξ := by
  have eq (z : Record K → ℝ) : (∑ ξ, z ξ * X ξ) =
      ∑ k ∈ range (K+1), ∑ ξ, if τ ξ = k then z ξ * X ξ else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun ξ _ => ?_
    rw [sum_eq_single_of_mem (τ ξ) (mem_range.mpr (Nat.lt_succ_of_le (ht ξ)))
      fun k _ h => ite_eq_right (Ne.symm h),ite_eq_left rfl]
  rw [eq w,eq w']
  refine sum_le_sum fun k _ => sum_le_of_block (k := k) fun ξ => ?_
  by_cases h : τ ξ = k
  · have aux (z : Record K → ℝ) : (∑ η ∈ block k ξ, if τ η = k then z η * X η else 0) =
        (∑ η ∈ block k ξ, z η) * X ξ := by
      rw [sum_mul]
      refine sum_congr rfl fun η hη => ?_
      rw [ite_eq_left (Eq.mp (hk k ξ η (mem_block.mp hη)) h),hX k ξ η h (mem_block.mp hη)]
    rw [aux,aux]
    exact mul_le_mul_of_nonneg_right (hw k ξ h) (h0 ξ)
  · exact le_of_eq (sum_congr rfl fun η hη => by
      have h₁ : τ η ≠ k := fun h' => h (Eq.mpr (hk k ξ η (mem_block.mp hη)) h')
      rw [ite_eq_right h₁,ite_eq_right h₁])

theorem card_block_mul_pow {k : ℕ} (hk : k ≤ K) (ξ : Record K) :
    (#(block k ξ) : ℝ) * 2^k = 2^K := by
  induction hk using Nat.decreasingInduction with
  | self => rw [block_top,card_singleton,Nat.cast_one,one_mul]
  | of_succ k hk ih =>
    rw [← card_block_succ ⟨k,hk⟩ ξ,← ih,pow_succ]
    ring

variable {V Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Protocol V K} {q : V → Ω → ℝ} {pass : I → Record K → Ω → ℝ}
  {g : ℕ → Record K → Ω → ℝ} (h : Keeping P q pass g) (hq : Regular q μ)

include hq in
theorem sum_law {k : ℕ} (hk : k ≤ K) (ξ : Record K) :
    ∑ η ∈ block k ξ, P.law q μ (fun _ _ => 1) η = P.mass q μ k ξ / 2^k := by
  simp only [Protocol.law,one_mul,← sum_div]
  change (∑ η ∈ block k ξ, P.mass q μ K η) / 2^K = _
  rw [P.sum_mass hq hk,← card_block_mul_pow hk ξ,mul_div_mul_left _ _
    (show (#(block k ξ) : ℝ) ≠ 0 from (Nat.cast_pos.mpr card_block_pos).ne')]

theorem walk_mass {k : ℕ} (hk : k ≤ K) (ξ : Record K) :
    (h.walk hq).mass k ξ = P.cond q μ k (g K) ξ * P.mass q μ k ξ := by
  rw [keep_mass h hq,P.sum_mass hq hk,mul_div_cancel_left₀ _
    (show (#(block k ξ) : ℝ) ≠ 0 from (Nat.cast_pos.mpr card_block_pos).ne')]

theorem walk_start (ξ : Record K) :
    (h.walk hq).mass 0 ξ = P.total q μ (g K) := by
  rw [walk_mass h hq (Nat.zero_le K),P.mass_zero,mul_one,P.total_eq hq _ ξ]

include h hq in
theorem keep_total_add : P.total q μ (g K) + P.total q μ (fun ξ ω => 1 - g K ξ ω) = 1 := by
  rw [P.total_eq hq _ default,P.total_eq hq _ default,P.cond_sub hq (fun _ => integrable_const 1)
    (indicator_integrable (h.indicator K) (h.measurable K)),P.cond_const hq]
  ring

include h hq in
theorem keep_total_le : P.total q μ (g K) ≤ 1 := by
  rw [P.total_eq hq _ default]
  exact P.cond_le hq (indicator_integrable (h.indicator K) (h.measurable K))
    fun ξ ω => (indicator_mem (h.indicator K) ξ ω).2

/-- The law of the observations at the stop pays at most a factor two for returning to the
original prior, even when the final event depends on reports after the stop. -/
theorem mean_le_stopped (S : Low.Stop (h.walk hq))
    (hk : ∀ k, Known k fun ξ => S.time ξ = k)
    (hhalf : ∀ ξ, 1/2 ≤ P.cond q μ (S.time ξ) (g K) ξ) {X : Record K → ℝ}
    (hX : At S.time X) (h0 : ∀ ξ, 0 ≤ X ξ) :
    P.mean q μ X ≤ 2 * S.chance.tree.mean X := by
  rw [P.mean_law,Schatten.Tree.mean,mul_sum]
  simp only [← mul_assoc]
  refine sum_at_le S.le hk hX h0 fun k ξ ht => ?_
  subst k
  rw [sum_law hq (S.le ξ),← mul_sum]
  change _ ≤ 2 * ∑ η ∈ block (S.time ξ) ξ, S.chance.path K η
  rw [S.chance.sum_path (S.le ξ)]
  have h₁ := S.mass_eq (ξ := ξ) (k := S.time ξ) le_rfl
  rw [walk_start h hq,walk_mass h hq (S.le ξ)] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (hhalf ξ) (P.mass_pos hq (S.time ξ) ξ).le
  have h₃ := mul_le_of_le_one_left
    (mul_pos (by positivity : (0:ℝ) < 2 ^ S.time ξ) (S.chance.path_pos (S.time ξ) ξ)).le
    (keep_total_le h hq)
  rw [div_le_iff₀ (by positivity)]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
