module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Factor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Product

/-! Counting the endpoints and the coarse endpoints separately on each side of a
partition, and multiplying the corresponding mixed-norm budgets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block

open Finset
open MeasureTheory
open Price (mem_coarse factor)
open Price renaming coarse → cutTo
open Mixed (mass bill Fixed)

variable {ι : Type} [DecidableEq ι] {D A C : Finset ι}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B Y : ℝ} {W n : ℕ}

theorem coarse_sum (A D : Finset ι) (f : ι → ℕ) :
    ∑ x ∈ cutTo A D, f x = ∑ i ∈ D, if i ∈ A then f i else 0 := by
  rw [cutTo, sum_filter, sum_coe_sort D (fun i => if i ∈ A then f i else 0)]

theorem card_coarse (A D : Finset ι) : #(cutTo A D) = #(D ∩ A) := by
  have h := coarse_sum A D (fun _ => 1)
  rw [← sum_filter, show D.filter (· ∈ A) = D ∩ A by ext; simp] at h
  simpa using h

theorem coarse_compl [Fintype ι] (A D : Finset ι) : cutTo Aᶜ D = (cutTo A D)ᶜ := by
  ext x
  simp [mem_coarse]

theorem card_twice (A C D : Finset ι) :
    #(cutTo (cutTo C D) (cutTo A D)) = #(cutTo (A ∩ C) D) := by
  rw [card_coarse]
  congr 1
  ext x
  simp [mem_coarse]

theorem sum_parts (π : Finpartition D) (A : Finset ι) :
    ∑ P : ↥π.parts, #(cutTo A P.1) = #(cutTo A D) := by
  have he (V : Finset ι) : #(cutTo A V) = ∑ j ∈ V, if j ∈ A then 1 else 0 := by
    simpa using coarse_sum A V (fun _ => 1)
  simp only [he]
  rw [sum_coe_sort π.parts (fun P => ∑ j ∈ P, if j ∈ A then 1 else 0)]
  conv_rhs => rw [← π.biUnion_parts]
  exact (sum_biUnion π.supIndep.pairwiseDisjoint).symm

theorem prod_bill (π : Finpartition D) (A C : Finset ι) :
    ∏ P : ↥π.parts, bill B W Y n #(cutTo A P.1) #(cutTo (cutTo C P.1) (cutTo A P.1)) =
      bill B W Y n #(cutTo A D) #(cutTo (cutTo C D) (cutTo A D)) := by
  simp only [bill, card_twice, prod_mul_distrib, prod_pow_eq_pow_sum, sum_parts]

theorem bill_pair [Fintype ι] (A C D : Finset ι) :
    bill B W Y n #(cutTo A D) #(cutTo (cutTo C D) (cutTo A D)) *
      bill B W Y n #(cutTo Aᶜ D) #(cutTo (cutTo C D) (cutTo Aᶜ D)) =
        bill B W Y n #D #(cutTo C D) := by
  have h₁ : #(cutTo A D) + #(cutTo Aᶜ D) = #D := by
    rw [coarse_compl, card_add_card_compl, Fintype.card_coe]
  have h₂ : #(cutTo (cutTo C D) (cutTo A D)) +
      #(cutTo (cutTo C D) (cutTo Aᶜ D)) = #(cutTo C D) := by
    rw [card_coarse, card_coarse, coarse_compl, inter_comm, inter_comm (cutTo _ _)ᶜ,
      ← sdiff_eq_inter_compl, card_inter_add_card_sdiff]
  rw [bill, bill, bill, mul_mul_mul_comm, ← pow_add, ← pow_add, h₁, h₂]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block
end
