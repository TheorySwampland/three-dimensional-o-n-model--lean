module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Gram

/-! Contraction of two full rows into pairs of endpoints, deficit-mirror.md, L2.1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

variable {r : ℕ} {o : Fin r → Site} {d : Fin r → ℕ} {H : Fin r → Site → Site → ℝ}
  {S : Fin r → Finset Site} {b : ℝ}

theorem rows_on (h : ∀ i, Local (o i) (d i) b (H i))
    (hs : ∀ i, ∀ x ∈ S i, cell (o i) (d i) x ⊆ S i) (T : (Fin r → Site) → ℝ)
    {z : Fin r → Site} (hz : z ∈ Fintype.piFinset S) :
    rows o d H T z = ∑ x ∈ Fintype.piFinset S, (∏ i, H i (z i) (x i)) * T x := by
  refine sum_subset (fun x hx => Fintype.mem_piFinset.2 fun i =>
    hs i _ (Fintype.mem_piFinset.1 hz i) (Fintype.mem_piFinset.1 hx i)) ?_
  intro x _ hx
  rw [Fintype.mem_piFinset] at hx
  obtain ⟨i, hi⟩ := not_forall.mp hx
  rw [prod_eq_zero (mem_univ i) ((h i).zero hi), zero_mul]

/-- Summing the two products over the row indices acts on each slot independently. -/
theorem rowGram_prod (h : ∀ i, Local (o i) (d i) b (H i))
    (hs : ∀ i, ∀ x ∈ S i, cell (o i) (d i) x ⊆ S i)
    {x : Fin r → Site} (hx : x ∈ Fintype.piFinset S) (y : Fin r → Site) :
    (∏ i, rowGram (o i) (d i) (H i) (x i) (y i)) =
      ∑ z ∈ Fintype.piFinset S, (∏ i, H i (z i) (x i)) * (∏ i, H i (z i) (y i)) := by
  refine (prod_congr rfl fun i _ => (h i).rowGram_eq
    (hs i _ (Fintype.mem_piFinset.1 hx i)) (y i)).trans ?_
  rw [prod_univ_sum]
  exact sum_congr rfl fun z _ => prod_mul_distrib

/-- Both tables may be arbitrary. In particular one may be evaluated on reflected spins. -/
theorem rows_contract (h : ∀ i, Local (o i) (d i) b (H i))
    (hs : ∀ i, ∀ x ∈ S i, cell (o i) (d i) x ⊆ S i) (F G : (Fin r → Site) → ℝ) :
    ∑ z ∈ Fintype.piFinset S, rows o d H F z * rows o d H G z =
      ∑ x ∈ Fintype.piFinset S, ∑ y ∈ Fintype.piFinset S,
        (∏ i, rowGram (o i) (d i) (H i) (x i) (y i)) * (F x * G y) := by
  rw [sum_congr rfl fun z hz => congrArg₂ (· * ·) (rows_on h hs F hz) (rows_on h hs G hz)]
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [rowGram_prod h hs hx y, sum_mul]
  exact sum_congr rfl fun z _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
