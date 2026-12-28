module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Paste

/-! Passing from the two local estimates to the all-order bound of the
critical kernel. All sets to which local weights are assigned contain
at most K labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset Forest MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {M R K n : ℕ} {a B C D η : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {x : Label n → LatticeBond} {r : Label n → ℝ} {g : Label n → Label n}

/-- The remaining prediction estimate on separated groups after deleting
an arbitrary thermal subset. The deleted labels still count in the
separation and radius conditions. -/
def Split (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (B η a D : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Label n → LatticeBond), x ∈ positions (Label n) M R →
    ∀ (r : Label n → ℝ), Near R K x r → ∀ g, Separated K B η x r g →
      ∀ s : Finset (Label n), (∀ i ∈ s, heat i) → ∀ flag,
        ∃ v : Finset (Label n) → Tree (Label n), (∀ A ∈ leftover g s, (v A).Fits A) ∧
          |projection ν T M R K x g s flag| ≤
            ∏ A ∈ leftover g s, D^A.card * branch R a x r (v A) A

theorem estimate (hR : 0 < R) (ha : 0 ≤ a) (hη : 0 < η)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hl : Low ν T M R K a C) (hp : Split ν T M R K B η a D)
    (hx : x ∈ positions (Label n) M R) (hr : Near R K x r) (hs : Separated K B η x r g)
    (flag : Bool) :
    |kernel ν T M R (vacuum ν T M R K) n flag x| ≤
      (max (C * mark 1 a η) D)^Fintype.card (Label n) *
        ∑ s ∈ roots (Label n) K, ∑ p ∈ parents s, Forest.weight R a s p x r := by
  have hc := mul_nonneg hC (show 0 ≤ mark 1 a η from (Real.exp_pos _).le)
  rw [expand_kernel K g]
  refine sum_complete (pow_nonneg (le_max_of_le_left hc) _) hs.1 _ fun q hq => ?_
  have hv := mem_choices.mp hq
  have hq' (i) (hi : i ∈ q.1) : heat i := by
    obtain ⟨A,hA,hi⟩ := q.2.exists_mem hi
    exact (hv _ hA).1 i hi
  exact paste hc hD (fun A hA => hl.crossing hR ha hC hη hr hs (hv A hA).2.2
    (hv A hA).2.1) (hp n x hx r hr g hs q.1 hq' flag)

theorem dominated (hR : 0 < R) (hK : 0 < K) (ha : 0 ≤ a) (hB : 1 ≤ B)
    (hη : 0 < η) (ht : (B+2)^(2*K) * η < 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hl : Low ν T M R K a C) (hp : Split ν T M R K B η a D)
    (n : ℕ) (flag : Bool) :
    Dominated M R K a (max (C * mark 1 a η) D) (kernel ν T M R (vacuum ν T M R K) n flag) := by
  intro x hx
  obtain ⟨r,hr⟩ := near_exists (Nat.cast_pos.mpr hR) hK x
  obtain ⟨g,hs⟩ := group_exists hr hK hB hη ht
  exact ⟨r,hr.1,estimate hR ha hη hC hD hl hp hx hr hs flag⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
