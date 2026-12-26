module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Bill
import Mathlib.Tactic

/-! Sum the large-count hypothesis. The absolute value is taken after
integrating each innovation, so the factor of the mesh size is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Finset

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {b K R A : ℝ} {n : ℕ} {ν : Measure (World N V E (2*n))} [IsProbabilityMeasure ν]
    (w : Difference.Window b K R) (G : Graph N V E) (a : E → ℝ)
    (h : Support K R ν) (hn : 0 < n) (hl : Large G a b A ν)

include w h hn hl

theorem tail_le (rev : Bool) :
    |∫ ω, tail G a b rev ω ∂ν| ≤
      Ito.size b n * (∫ ω, bill G a b rev ω ∂ν)/262144 + (b/2)*A := by
  have hi (j) (hj : j ∈ Ito.later n) := integrable_largeTerm w G a h hn rev hj
  have hs (j) (hj : j ∈ Ito.later n) :
      Integrable (fun ω => ∑ i, largeTerm G a b rev j i ω) ν :=
    integrable_finsetSum _ fun i _ => hi j hj i
  have hc (j) (hj : j ∈ Ito.later n) :=
    integrable_charge w G a h (node_le rev j) (node_time w.hb hn hj rev)
  unfold tail bill
  rw [integral_finsetSum _ hs,integral_finsetSum _ hc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hd (j) (hj : j ∈ Ito.later n) :
      |∫ ω, ∑ i, largeTerm G a b rev j i ω ∂ν| ≤
      Ito.size b n * ((∫ ω, charge G a b (node rev j) ω ∂ν)/262144+A) := by
    rw [integral_finsetSum _ (fun i _ => hi j hj i)]
    exact (abs_sum_le_sum_abs _ _).trans (hl rev j hj)
  refine (sum_le_sum hd).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul, Ito.later_card,
    ← Ito.time_first b hn, Ito.time]
  ring

theorem tail_pair :
    (∫ ω, tail G a b false ω ∂ν) - (∫ ω, tail G a b true ω ∂ν) ≤
      Ito.size b n * ((∫ ω, bill G a b false ω ∂ν)+(∫ ω, bill G a b true ω ∂ν))/262144 +
      b*A := by
  have hf := (abs_le.mp (tail_le w G a h hn hl false)).2
  have hr := (abs_le.mp (tail_le w G a h hn hl true)).1
  linarith only [hf,hr]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
