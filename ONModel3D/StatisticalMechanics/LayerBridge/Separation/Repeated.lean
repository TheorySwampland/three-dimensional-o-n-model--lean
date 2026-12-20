module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Measures

/-! Pass from continuous joint tests to the repeated endpoint. Apply the
graph support argument with the same density version at both endpoints,
os/vector/bridge.md, lines 61 and 97–118. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram Prism LayerChain
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {i j : Fin N} {k : Fin 3} {β E ε : ℝ}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)} {B D : Finset Site}
variable {a b c : ℤ}

namespace Rows

variable (R : Rows μ k B a b c)

theorem log_pair (Q : RowDensity B ν) (hg : IsGibbsState β μ)
    (hu : PairUpper k B a c μ ν E) :
    ∀ᵐ x ∂(rowLaw B μ).toMeasure, Real.log (R.pair (x,x)) ≤
      Real.log (Q.q x) + Real.log (Q.q x) + E := by
  apply Filter.Eventually.filter_mono (rowLaw_equivalent B hg).1.ae_le
  refine pair_diagonal (m := reference N B) (f := fun x => Real.log (Q.q x)) Q.measurable.log
    (P := fun z => Real.log (R.pair z)) (R.pair.continuous.log (fun z => (R.pair_pos z).ne')) ?_
  filter_upwards [R.pair_le Q hu] with z hz
  have he := Real.log_le_log (R.pair_pos z) hz
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (Q.positive _) (Q.positive _)).ne',
    Real.log_exp, Real.log_mul (Q.positive _).ne' (Q.positive _).ne',add_comm E] at he
  exact he

theorem log_triple (Q : RowDensity B ν) (hg : IsGibbsState β μ)
    (hl : TripleLower k B a b c μ ν E) :
    ∀ᵐ x ∂(rowLaw B μ).toMeasure, ∀ᵐ y ∂(rowLaw B μ).toMeasure,
      Real.log (Q.q x) + Real.log (Q.q y) + Real.log (Q.q x) - E ≤
        Real.log (R.triple (x,y,x)) := by
  have hk : ∀ᵐ x ∂reference N B, ∀ᵐ y ∂reference N B,
      Real.log (Q.q x) + Real.log (Q.q y) + Real.log (Q.q x) - E ≤
        Real.log (R.triple (x,y,x)) := by
    refine triple_diagonal (m := reference N B) (f := fun x => Real.log (Q.q x)) Q.measurable.log
      (Q := fun z => Real.log (R.triple z))
      (R.triple.continuous.log (fun z => (R.triple_pos z).ne')) ?_
    filter_upwards [R.triple_ge Q hl] with z hz
    have hp := mul_pos (Q.positive z.1) (Q.positive z.2.1)
    have hq := mul_pos hp (Q.positive z.2.2)
    have he := Real.log_le_log (mul_pos (Real.exp_pos _) hq) hz
    rw [Real.log_mul (Real.exp_pos _).ne' hq.ne',Real.log_exp,
      Real.log_mul hp.ne' (Q.positive _).ne', Real.log_mul (Q.positive _).ne' (Q.positive _).ne',
      add_comm (-E),← sub_eq_add_neg] at he
    exact he
  have ha := (rowLaw_equivalent B hg).1.ae_le
  exact (hk.filter_mono ha).mono fun _ h => h.filter_mono ha

theorem comparison (P : RowDensity B ν) (Q : RowDensity B ρ) (hg : IsGibbsState β μ)
    (hl : TripleLower k B a b c μ ν E) (hu : PairUpper k B a c μ ρ E)
    (he : Patch.TestBound B μ ν ε) : Nonempty (Comparison β R E ε) :=
  ⟨⟨fun x => Real.log (P.q x),fun x => Real.log (Q.q x),
    P.integrable_log μ,Q.integrable_log μ,R.log_triple P hg hl,R.log_pair Q hg hu,
    P.entropy_le hg he,Q.entropy_nonneg hg⟩⟩

end Rows

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
