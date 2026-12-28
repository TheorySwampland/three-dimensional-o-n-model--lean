module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Residue

/-! Isolate the unique whole-block term in the exact zero expectation
of a corrected thermal word. This is the induction equation for the
cumulant, with no division by a state-dependent coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Cumulant Finset MeasureTheory Prediction
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
  (wick Series power expo_empty)
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {M R K m : ℕ}
  {g : I → I} {B η : ℝ} {x : I → LatticeBond} {r : I → ℝ}

def term (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (x : I → LatticeBond) (g : I → I) (q : Choice I) : ℝ :=
  (∏ A ∈ q.2.parts, -block ν T M R x A) * rest ν T M R K x g q.1

omit [Nonempty I] in
private theorem expansion (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : ℕ → ℝ) (M R K : ℕ) (x : I → LatticeBond) (g : I → I)
    (σ : SpinConfiguration 2) :
    corrected ν T M R K x univ σ =
      ∑ q ∈ choices g (fun _ => True) K, (∏ A ∈ q.2.parts, -block ν T M R x A) *
        ∏ A ∈ leftover g q.1, corrected ν T M R K x A σ := by
  have he := expand (block ν T M R x) (fun i => Forest.thermal ν T M R (x i) σ)
    g (fun _ => True) K
  have hu (b : Series I ℝ) : Cumulant.restrict (fun _ => True) b = b := by
    funext A
    simp [Cumulant.restrict,Series.cut]
  simp only [hu] at he
  refine he.trans (sum_congr rfl fun q _ => congrArg (_ * ·) ?_)
  exact (over_groups g q.1 (fun A => corrected ν T M R K x A σ)
    (by simp [corrected,wick,Series.mul_empty,power])).symm

theorem sum_zero (hK : Fintype.card I ≤ K) :
    (∑ q ∈ choices g (fun _ => True) K, term ν T M R K x g q) = 0 := by
  have h := mean_corrected (K := K) (ν := ν) (T := T) (M := M) (R := R) (x := x)
    univ_nonempty (by rw [card_univ]; exact hK)
  have hi (q : Choice I) : Integrable (fun σ => (∏ A ∈ q.2.parts, -block ν T M R x A) *
      ∏ A ∈ leftover g q.1, corrected ν T M R K x A σ) ν.toMeasure :=
    (continuous_const.mul (continuous_finsetProd _ fun _ _ =>
      continuous_corrected ..)).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold mean at h
  rw [funext (expansion ν T M R K x g)] at h
  rw [integral_finsetSum _ fun q _ => hi q] at h
  simp_rw [integral_const_mul] at h
  exact h

theorem term_whole :
    term ν T M R K x g (whole I) = -block ν T M R x univ := by
  have hz : leftover g univ = ∅ := by
    ext A
    simp [mem_leftover,Cumulant.residual]
  rw [term,whole_parts,prod_singleton,rest,show (whole I).1 = univ from rfl,hz]
  simp

theorem equation (hi : Fintype.card I = m+1) (hk : m+1 ≤ K)
    (hs : Separated m B η x r g) :
    block ν T M R x univ =
      ∑ q ∈ (choices g (fun _ => True) K).erase (whole I), term ν T M R K x g q := by
  have he := sum_zero (ν := ν) (M := M) (R := R) (T := T) (x := x) (g := g)
    (hi.le.trans hk)
  rw [← sum_erase_add _ _ (whole_mem hi hk hs),term_whole,← sub_eq_add_neg,
    sub_eq_zero] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
