module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Weight
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The mixed remainder after lifting to the endpoint space. The constant may depend on the
volume and on the truncation, but the bound keeps the factor of the small gain and is independent
of the number of phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open MeasureTheory Finset Schatten Endpoint
open Report (Record)

variable {A : ℝ}

/-- Entrywise bound up to the common maximal order. -/
theorem mixed_uniform (hA : 1 ≤ A) (J : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {Q : V → Ω → ℝ} {v : Ω → ℝ} {g : ℝ} (k : Fin K) (ξ : Record K), Tame μ v →
        (∀ ω, T.signal k ξ ω = T.raw k ξ ω + v ω) → (∀ ω, |T.raw k ξ ω| ≤ g) → 0 ≤ g → g ≤ 1 →
        (∀ x, Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ A) → T.mass k.val ξ ≠ 0 →
        T.mass (k.val+1) ξ ≠ 0 → |T.drift k ξ| ≤ 1/2 →
        ∀ a b : Entry V, a.1 ≤ J → b.1 ≤ J →
          |T.mixedTable Q k ξ a b v| ≤
            C * (g * (g + T.mean k.val ξ (fun ω => |v ω|))^2 * (1 + T.wide k.val ξ fun _ => 1)) := by
  choose D hD h using mixedTable_le hA
  let C (i : Fin (J+1) × Fin (J+1)) := D i.1.val i.2.val
  have hC (i : Fin (J+1) × Fin (J+1)) : 0 ≤ C i := (hD _ _).le
  refine ⟨∑ i, C i, sum_nonneg fun i _ => hC i, fun {Ω V} _ {μ K} T {Q v g} k ξ hv hs hg hg0 hg1 hQ hQA
    hm hm' hd a b ha hb => ?_⟩
  have h1 : 0 ≤ T.wide k.val ξ fun _ => 1 :=
    div_nonneg (integral_nonneg fun ω => mul_nonneg (T.shadow_nonneg k.val ξ ω) zero_le_one)
      (T.mass_nonneg _ _)
  exact (h _ _ T k ξ hv hs hg hg1 hQ hQA hm hm' hd a.2 b.2).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := C) (fun i _ => hC i) (mem_univ (⟨a.1,Nat.lt_succ_of_le ha⟩,⟨b.1,Nat.lt_succ_of_le hb⟩))) (by positivity))

/-- After every lift into the pair of marked endpoint spaces, the cost per report is bounded
by a deterministic multiple of a predictable quantity. -/
theorem mixed_raised (hA : 1 ≤ A) (J : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (B : ℝ) (L R : ℕ) (H : V → ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ C, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {Q : V → Ω → ℝ} {v : Ω → ℝ} {g : ℝ} (k : Fin K) (ξ : Record K), Tame μ v →
        (∀ ω, T.signal k ξ ω = T.raw k ξ ω + v ω) → (∀ ω, |T.raw k ξ ω| ≤ g) → 0 ≤ g → g ≤ 1 →
        (∀ x, Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ A) → T.mass k.val ξ ≠ 0 →
        T.mass (k.val+1) ξ ≠ 0 → |T.drift k ξ| ≤ 1/2 →
        ∀ (site : Fin K → V) (m : ℕ) (I I' : Option (Set V)),
          norm 4 (raise (Report.final (J := J)) (labelWeight site m B L R H u I)
            (labelWeight site m B L R H u I') Report.table k
            (fun a b => T.mixedTable Q k ξ a b v)) ≤
          C * (g * (g + T.mean k.val ξ (fun ω => |v ω|))^2 * (1 + T.wide k.val ξ fun _ => 1)) := by
  obtain ⟨D,hD,h⟩ := mixed_uniform hA J
  refine ⟨totalSquare J B L R H u * D, mul_nonneg (totalSquare_nonneg hu) hD,
    fun {Ω} _ {μ K} T {Q v g} k ξ hv hs hg hg0 hg1 hQ hQA hm hm' hd site m I I' => ?_⟩
  have h1 : 0 ≤ T.wide k.val ξ fun _ => 1 :=
    div_nonneg (integral_nonneg fun ω => mul_nonneg (T.shadow_nonneg k.val ξ ω) zero_le_one)
      (T.mass_nonneg _ _)
  rw [mul_assoc]
  exact (norm_four_le_two _).trans (raise_norm_le _ (labelWeight_sq_le site m hu I)
    (labelWeight_sq_le site m hu I') (by positivity) fun a b _ _ =>
      h T k ξ hv hs hg hg0 hg1 hQ hQA hm hm' hd _ _ (Nat.le_of_lt_succ a.1.isLt)
        (Nat.le_of_lt_succ b.1.isLt))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end
