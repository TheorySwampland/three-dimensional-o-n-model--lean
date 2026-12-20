module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Bond

/-! The angular partition ratio of continuity/state.md, lines 19–23,
applied at fixed radii as in continuity/resample.md, line 138.
The two endpoint radii remain inside each bond gap. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open QuantumFieldTheory.SpinField.Critical
open Activation (Record)

variable {N : ℕ+} {i j : Fin N} {β : ℝ}
  {S : Finset LatticeBond} {D : Finset Site} {d : LatticeBond → ℝ}

theorem ratio_bound (hβ : 0 ≤ β) (hS : Inside S D) (hd : ∀ e ∈ S, d e ∈ Set.Icc 0 β)
    (U : Record i j) (v : ↥(incidentBonds D) → Circle) :
    let q := XY.bondCharge D
    let A := Amplitude.coupling β D (Amplitude.length U)
    |XY.partitionRatio q A (drop S d D U) v - XY.partitionRatio q A (drop S d D U) 1| ≤
      Real.exp (3 * ∑ e ∈ S, d e) *
        ∑ e : ↥(incidentBonds D), XY.cut S d D e * (radiusPair U e.val * XY.gap q A v e) := by
  intro q A
  have hA : ∀ e, 0 ≤ A e := Amplitude.coupling_nonneg hβ D (Amplitude.length_nonneg U)
  have hc (e) : XY.cut S d D e ∈ Set.Icc 0 β := by
    unfold XY.cut
    split
    · exact hd _ ‹_›
    · exact ⟨le_rfl,hβ⟩
  have he (e) : drop S d D U e = XY.cut S d D e * radiusPair U e.val := by
    simp only [drop,XY.cut,ite_mul,zero_mul]
  have hn (e) : 0 ≤ drop S d D U e := by
    rw [he]
    exact mul_nonneg (hc e).1 (radiusPair_mem U _).1
  have ha (e) : drop S d D U e ≤ A e := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (hc e).2 (radiusPair_mem U _).1
  refine (XY.ratio_bound q hn ha v).trans ?_
  have hs : (∑ e, drop S d D U e) ≤ ∑ e ∈ S, d e := by
    rw [drop,XY.sum_cut hS.subset]
    exact Finset.sum_le_sum fun e h =>
      mul_le_of_le_one_right (hd e h).1 (radiusPair_mem U e).2
  have hg : 0 ≤ ∑ e, drop S d D U e * XY.gap q A v e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hn e) (XY.gap_nonneg q hA v e)
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3))) hg).trans_eq ?_
  simp only [he,mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
end
