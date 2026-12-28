module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Single

/-! The first cumulant of the centered table vanishes. At a higher
order it suffices to work on a label type of precisely that cardinality
and to control its full-set cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Cumulant Forest Finset MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
  (expo_cumulant moment cumul_apply cumulant_map map_block expo_insert expo_empty Series)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {M R m : ℕ}
  {a L C : ℝ}

theorem first (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R : ℕ) (a : ℝ) : Low ν T M R 1 a 1 := by
  intro I _ _ x A hn ha
  obtain ⟨i,rfl⟩ := card_eq_one.mp (ha.antisymm (card_pos.mpr hn))
  let t : Cumulant.Tree I := ⟨i,id,fun _ => 0⟩
  have ht : t.Fits {i} := by simp [Tree.Fits,t]
  have h := congrFun (expo_cumulant (mean_one ν) (fun j => thermal ν T M R (x j))) {i}
  have he := expo_insert (block ν T M R x) (notMem_empty i)
  rw [Series.mul_empty,expo_empty,mul_one,Series.slot_apply _ (notMem_empty _)] at he
  have hz : block ν T M R x {i} = 0 := by
    refine he.symm.trans (h.trans ?_)
    simp [moment,thermal_center]
  refine ⟨t,ht,fun j _ l _ => ?_⟩
  rw [hz,abs_zero,one_pow,one_mul]
  exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem step (hL : 0 ≤ L) (hC : L ≤ C) (h : Low ν T M R m a L)
    (hs : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I],
      Fintype.card I = m+1 → ∀ x : I → LatticeBond,
      ∃ t : Cumulant.Tree I, t.Fits univ ∧
        ∀ i j, |block ν T M R x univ| ≤ C^Fintype.card I *
          t.product R a x univ * mark R a (gap (x i) (x j))) :
    Low ν T M R (m+1) a C := by
  intro I _ _ x A hn ha
  by_cases hA : A.card ≤ m
  · obtain ⟨t,ht,hb⟩ := h x A hn hA
    exact ⟨t,ht,fun i hi j hj => (hb _ hi _ hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hL hC _) (Real.exp_pos _).le) (Real.exp_pos _).le)⟩
  have hcard : Fintype.card ↥A = m+1 := by rw [Fintype.card_coe]; omega
  have : Nonempty ↥A := Fintype.card_pos_iff.mp (by omega)
  let e : ↥A ↪ I := Function.Embedding.subtype _
  have hm : univ.map e = A := map_block A
  have hb : block ν T M R x A = block ν T M R (x ∘ e) univ := by
    conv_lhs => rw [← hm]
    exact cumulant_map (mean ν) e (fun i => thermal ν T M R (x i)) univ_nonempty
  let P := fun y : ℝ => ∀ i ∈ A, ∀ j ∈ A,
    |block ν T M R x A| ≤ C^A.card * y * mark R a (gap (x i) (x j))
  have hm' := tree_map e x univ R a P
  rw [hm] at hm'
  refine hm'.mpr ?_
  obtain ⟨t,ht,hb'⟩ := hs hcard (x ∘ e)
  refine ⟨t,ht,fun i hi j hj => ?_⟩
  rw [hb,← Fintype.card_coe]
  exact hb' ⟨i,hi⟩ ⟨j,hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
