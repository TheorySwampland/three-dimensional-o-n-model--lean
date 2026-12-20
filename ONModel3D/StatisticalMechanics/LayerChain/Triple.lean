module

public import ONModel3D.StatisticalMechanics.LayerChain.Law

/-! The exact three-row formula in center-plane/short.md, lines 26–29.
The lower and upper conditional means are computed from the two adjacent
marginals of the original law, with no independence assumed for that law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Stack

variable {N : ℕ+} (D : Stack N)

theorem law_triple {i n : ℕ} (hi : i + 2 ≤ n) (F G H : C(D.Row,ℝ)) :
    (∫ σ, F (D.row i σ) * G (D.row (i+1) σ) * H (D.row (i+2) σ) ∂(D.law n).toMeasure) =
      ∫ σ, D.before F (D.row (i+1) σ) * G (D.row (i+1) σ) *
        D.after H (D.row (i+1) σ) ∂D.μ.toMeasure := by
  let A : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => F (D.row i σ) * G (D.row (i+1) σ),
      (F.continuous.comp (D.continuous_row i)).mul
        (G.continuous.comp (D.continuous_row (i+1)))⟩
  have hA (j : ℕ) (hj : i+1 < j) (σ : SpinConfiguration N) (x : D.Row) :
      A (D.replace j σ x) = A σ := by
    simp only [A,ContinuousMap.coe_mk,D.row_replace (by omega : i ≠ j),
      D.row_replace (Nat.ne_of_lt hj)]
  let B : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => A σ * H (D.row (i+2) σ),
      A.continuous.mul (H.continuous.comp (D.continuous_row (i+2)))⟩
  have hB (j : ℕ) (hj : i+2 < j) (σ : SpinConfiguration N) (x : D.Row) :
      B (D.replace j σ x) = B σ := by
    simp only [B,ContinuousMap.coe_mk,hA j (by omega),D.row_replace (Nat.ne_of_lt hj)]
  refine (D.law_prefix hi B hB).trans ?_
  refine (D.integrate_last (i+1) A (hA _ (Nat.lt_succ_self _))
    (H.comp ⟨Prod.snd,continuous_snd⟩)).trans ?_
  let T : C(D.Row × D.Row,ℝ) :=
    ⟨fun z => F z.1 * G z.2 * D.after H z.2,
      ((F.continuous.comp continuous_fst).mul (G.continuous.comp continuous_snd)).mul
        ((D.after H).continuous.comp continuous_snd)⟩
  have hp := D.law_pair (Nat.lt_succ_self i) T
  rw [integral_law] at hp
  refine hp.trans ?_
  simpa only [T,ContinuousMap.coe_mk,ContinuousMap.mul_apply,mul_assoc] using
    D.integral_before i F (G * D.after H)

end Stack

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
