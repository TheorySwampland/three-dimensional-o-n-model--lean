module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Cluster
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Seat

/-! Seats of the original and auxiliary vertices. Adding a label at a marked site adds
one seat. A pair of contracted double labels removes two of the original seats. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset Selector.Circle
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum)

variable {ι : Type} [LinearOrder ι] [Fintype ι] {s A D : Finset ι} {u v : ι}

abbrev base (u : ι) : ι ×ₗ Bool := toLex (u, false)
abbrev extra (u : ι) : ι ×ₗ Bool := toLex (u, true)

def weights (W : ι → ι → ℝ) (a b : ι ×ₗ Bool) : ℝ := W (ofLex a).1 (ofLex b).1

theorem seats_subset (h : D ⊆ s) : seats s D ⊆ seats s s := by
  intro p hp
  rw [mem_seats] at hp ⊢
  split_ifs at hp ⊢
  · exact h hp
  · exact hp

theorem base_mem {p : ι ×ₗ Bool} (hp : p ∈ seats s s) : (ofLex p).1 ∈ s := by
  simpa only [mem_seats, ite_self] using hp

theorem seats_extra (s D : Finset ι) (u : ι) :
    seats s (insert u D) = insert (extra u) (seats s D) := by
  ext p
  obtain ⟨⟨v, b⟩, rfl⟩ := toLex.surjective p
  cases b <;> simp [mem_seats, extra]

theorem seats_remove (s : Finset ι) (u v : ι) :
    seats (s \ {u, v}) ∅ = ((seats s ∅).erase (base u)).erase (base v) := by
  rw [(erase_seat s ∅ u).1, (erase_seat _ ∅ v).1]
  congr 1
  ext k
  simp [and_comm, and_assoc, and_left_comm]

theorem seats_aux (s T D : Finset ι) :
    seats (s ∪ T) D = seats s D ∪ seats T ∅ := by
  ext p
  obtain ⟨⟨v, b⟩, rfl⟩ := toLex.surjective p
  cases b <;> simp [mem_seats]

theorem seats_disjoint (h : Disjoint s A) : Disjoint (seats s s) (seats A ∅) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  exact disjoint_left.mp h (base_mem hp) (base_mem (seats_subset (empty_subset _) hq))

theorem sum_seats_powerset (A : Finset ι) (F : Finset (ι ×ₗ Bool) → ℝ) :
    (∑ T ∈ A.powerset, F (seats T ∅)) = ∑ T ∈ (seats A ∅).powerset, F T := by
  have h1 (s : Finset ι) : seats s ∅ = s.image base := by
    ext p
    obtain ⟨⟨v, b⟩, rfl⟩ := toLex.surjective p
    cases b <;> simp [mem_seats, base]
  have h2 : Function.Injective (base : ι → ι ×ₗ Bool) := by
    intro v w h
    simpa [base] using h
  simp only [h1]
  rw [powerset_image, sum_image]
  exact (Finset.image_injective h2).injOn

variable {W : (ι ×ₗ Bool) → (ι ×ₗ Bool) → ℝ} {H : (ι ×ₗ Bool) → ℝ} {r K : ℝ}

theorem remove_seats (h : Range W H (seats s s) r K) (hr : 1 ≤ r)
    (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) :
    matching W H (seats (s \ {u, v}) ∅) ≤ matching W H (seats s ∅) := by
  have hs : seats s ∅ ⊆ seats s s := seats_subset (empty_subset _)
  have ht := h.remove_two hs (u := base u) (v := base v)
    (by simpa [mem_seats, base] using hu) (by simpa [mem_seats, base] using hv)
    (by simpa [base] using hne)
  rw [← seats_remove] at ht
  have h0 := (le_abs_self _).trans (ht.trans (show 1 / r ^ 2 ≤ 1 by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hr)))
  rwa [div_le_one (h.positive hs)] at h0

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
