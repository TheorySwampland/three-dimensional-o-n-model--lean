module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Term

/-! At order at most K the number of proper choices is bounded by a
constant depending only on K. Take the largest term before choosing a
tree, so one tree controls the cumulant at every pair of positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Cumulant Forest Finset MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {M R K m : ℕ}
  {g : I → I} {B η a D C : ℝ} {x : I → LatticeBond} {r : I → ℝ}

def count (K : ℕ) : ℝ := ((2^(2^K) : ℕ) : ℝ)

theorem count_one (K : ℕ) : 1 ≤ count K := by
  unfold count
  exact_mod_cast (show (1:ℕ) ≤ 2^(2^K) from one_le_pow₀ (by norm_num))

private theorem available (g : I → I) (K : ℕ) :
    ((choices g (fun _ => True) K).erase (whole I)).Nonempty := by
  let q : Choice I := ⟨∅,default⟩
  have hq : q.2.parts = ∅ :=
    StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.parts_empty _
  refine ⟨q,mem_erase.mpr ⟨?_,mem_choices.mpr fun A hA => ?_⟩⟩
  · intro he
    exact (univ_nonempty (α := I)).ne_empty (congrArg Sigma.fst he.symm)
  · rw [hq] at hA
    exact (notMem_empty _ hA).elim

theorem all_bound (hR : 0 < R) (ha : 0 ≤ a) (hC : 0 < C)
    (hd : Diameter x D) (hi : Fintype.card I = m+1) (hk : m+1 ≤ K)
    (hs : Separated m B η x r g)
    (h : ∀ q ∈ (choices g (fun _ => True) K).erase (whole I),
      ∃ t : Cumulant.Tree I, t.Fits univ ∧
        |term ν T M R K x g q| ≤ C^Fintype.card I * t.product R a x univ * mark R a D) :
    ∃ t : Cumulant.Tree I, t.Fits univ ∧
      ∀ i j, |block ν T M R x univ| ≤ (count K * C)^Fintype.card I *
        t.product R a x univ * mark R a (gap (x i) (x j)) := by
  let F := term ν T M R K x g
  let A := (choices g (fun _ => True) K).erase (whole I)
  obtain ⟨q,hq,hm⟩ := exists_max_image A (fun q => |F q|) (available g K)
  obtain ⟨t,ht,hb⟩ := h q hq
  refine ⟨t,ht,fun i j => ?_⟩
  have hp : (A.card : ℝ) ≤ (count K)^Fintype.card I := by
    refine le_trans ?_ (le_self_pow₀ (count_one K) (Fintype.card_pos (α := I)).ne')
    unfold count
    exact_mod_cast (card_le_card (erase_subset (whole I) _)).trans (number g (hi.le.trans hk))
  have hu := sum_le_card_nsmul _ _ _ hm
  rw [nsmul_eq_mul] at hu
  rw [equation hi hk hs]
  refine (abs_sum_le_sum_abs ..).trans (hu.trans ?_)
  have hp' := (zero_le_one.trans (count_one K))
  have hm' := mark_mono hR ha (gap_pos ..) (hd.1 i j)
  have ht' : 0 ≤ t.product R a x univ := (Real.exp_pos _).le
  refine (mul_le_mul hp hb (abs_nonneg _) (pow_nonneg hp' _)).trans ?_
  rw [mul_pow,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hm' (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
