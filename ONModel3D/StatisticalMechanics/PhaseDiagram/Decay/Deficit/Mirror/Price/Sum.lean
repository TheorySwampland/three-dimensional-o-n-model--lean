module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Full

/-! Summing the full position cost in boxes with possibly different centers. For a single
square the loss is a sixth power of the number of positions per label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset

open Cumulant.Count (fullEnergy fullPrice fullPrice_sq)

theorem full_sum {α K : ℝ} (ha : 0 ≤ α) (ha' : α < 1) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ L : ℝ, 1 ≤ L → ∀ (ι : Type) [Fintype ι],
      Fintype.card ι ≤ n → ∀ (o : ι → Site) (X : Finset (ι → Site)),
        (∀ x ∈ X, ∀ i c, |(x i c : ℝ) - o i c| ≤ K*L) →
          ∑ x ∈ X, Real.exp (α * fullEnergy L x) ≤ (C*n)^(6*Fintype.card ι) * L^(3*Fintype.card ι) := by
  obtain ⟨C,hc,h⟩ := table_sum ha ha' hK
  exact ⟨C,hc,fun n hn L hL ι _ hd => h n hn L hL ι hd (Cumulant.Count.rows fun _ _ => False)
    (Cumulant.Count.offset (fun _ _ => False) 0)⟩

theorem square_sum {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ L : ℝ, 1 ≤ L → ∀ (ι : Type) [Fintype ι],
      Fintype.card ι ≤ n → ∀ (o : ι → Site) (X : Finset (ι → Site)),
        (∀ x ∈ X, ∀ i c, |(x i c : ℝ) - o i c| ≤ K*L) →
          ∑ x ∈ X, fullPrice L x ^ 2 ≤ (C*n)^(6*Fintype.card ι) * L^(3*Fintype.card ι) := by
  simp only [fullPrice_sq]
  exact full_sum (by norm_num) (by norm_num) hK

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
