module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Low

/-! The real phase of a Wick contraction at imaginary values of the magnetic variables.
After signs have been extracted each internal pair has negative weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset Selector.Circle
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)

variable {ι : Type} [LinearOrder ι] {W : ι → ι → ℝ} {S D A : Finset ι}

def phase (m : ℕ) : ℝ := (Complex.I ^ m).re

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add_two (m : ℕ) : phase (m + 2) = -phase m := by
  simp [phase, pow_add, Complex.I_sq]

theorem paired_eq (hW : ∀ u v, W u v = W v u) (S : Finset ι) :
    paired W S = phase S.card * pairSum W S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp [pairSum_empty]
    rw [paired, pairSum_expand (fun k l => congrArg Neg.neg (hW k l)) S hu,
      pairSum_expand hW S hu, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have he : S.card = ((S.erase u).erase v).card + 2 := by
      have h1 := card_erase_add_one hu
      have h2 := card_erase_add_one hv
      omega
    change -W u v * paired W ((S.erase u).erase v) = _
    rw [ih _ ((erase_subset _ _).trans_ssubset (erase_ssubset hu)), he, phase_add_two]
    ring

/-- The auxiliary transform of any table with doubled labels in `D`. -/
def transform (t : ℝ) (A S D : Finset ι) (F : Finset ι → Finset ι → ℝ) : ℝ :=
  ∑ T ∈ A.powerset, ((-t) ^ T.card * phase (S.card + D.card + T.card)) * F (S ∪ T) D

variable [Fintype ι]

theorem partialSum_eq (hW : ∀ u v, W u v = W v u) (hs : Disjoint S A) (t : ℝ) (D : Finset ι) :
    partialSum W t A S D = transform t A S D (seatSum W) := by
  rw [partialSum, auxiliary, ← sum_seats_powerset]
  refine sum_congr rfl fun T hT => ?_
  have h1 := hs.mono_right (mem_powerset.mp hT)
  rw [← seats_aux, paired_eq (W := weights W) (fun _ _ => hW _ _),
    card_seats (S ∪ T) D, card_union_of_disjoint h1,
    card_seats, card_empty, Nat.add_zero, show S.card + T.card + D.card =
      S.card + D.card + T.card by omega, mul_assoc]
  rfl

theorem transform_contraction (hW : ∀ u v, W u v = W v u) (hs : Disjoint S A)
    (hd : D ⊆ S) {E : Finset ι → ℝ} (he : E D = 0 ∨ D.card = 2) (c t : ℝ) :
    transform t A S D (contraction W c E) =
      (c / 2) ^ D.card * partialSum W t A S D +
        E D * partialSum W t A (S \ D) ∅ := by
  rw [partialSum_eq hW hs, partialSum_eq hW (hs.mono_left sdiff_subset)]
  simp only [transform, contraction, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have h1 := hs.mono_right (mem_powerset.mp hT)
  have h2 : (S ∪ T) \ D = S \ D ∪ T := by
    ext a
    simp only [mem_sdiff, mem_union]
    have h3 (ha : a ∈ T) : a ∉ D := fun hm => disjoint_left.mp h1 (hd hm) ha
    tauto
  rw [h2, seatSum_single hW, card_empty, Nat.add_zero]
  rcases he with he | he
  · rw [he]
    ring
  · have h3 : S.card + D.card + T.card = ((S \ D).card + T.card + 2) + 2 := by
      have := card_sdiff_add_card_eq_card hd
      omega
    rw [h3, phase_add_two, phase_add_two]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
