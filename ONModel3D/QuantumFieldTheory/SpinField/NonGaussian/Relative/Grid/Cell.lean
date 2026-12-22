module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Grid.Neighbor
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Sampling

/-! An exact dyadic partition for the relative moment recursion.
Actual incoming mass is counted just once at each subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open Encounter NearLeg
open scoped Classical

variable {o : Site} {L l : ℕ} {f : Site → ℝ}

def cell (o : Site) (l : ℕ) (i : Fin 3 → Fin L) := cube (child o l i) l

theorem cell_sum (o : Site) (l : ℕ) (S : Finset (Fin 3 → Fin L)) (f : Site → ℝ) :
    ∑ y ∈ S.biUnion (cell o l), f y = ∑ i ∈ S, ∑ y ∈ cell o l i, f y := by
  refine Finset.sum_biUnion ?_
  intro i _ j _ hij
  exact Finset.disjoint_left.mpr fun _ hx hy => hij (child_unique hx hy)

theorem partition (o : Site) (L : ℕ) (hl : 1 ≤ l) (f : Site → ℝ) :
    ∑ i : Fin 3 → Fin L, ∑ y ∈ cell o l i, f y = ∑ y ∈ cube o (L*l), f y := by
  rw [← cell_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  rw [Finset.mem_biUnion]
  exact ⟨fun ⟨i,_,hi⟩ => child_cube_subset o l i hi,fun hy => by
    obtain ⟨i,hi⟩ := exists_child hl hy
    exact ⟨i,Finset.mem_univ _,hi⟩⟩

theorem ball_le {T : ℝ} (hT : 0 ≤ T) (hl : 1 ≤ l)
    (hf : ∀ x ∈ cube o (L*(2*l)), 0 ≤ f x)
    (hc : ∀ i : Fin 3 → Fin L, ∑ x ∈ cell o (2*l) i, f x ≤ T) (y : Site) :
    ballMass (cube o (L*(2*l))) l f y ≤ 27*T := by
  let A := (cube o (L*(2*l))).filter fun x => dist x y < (l:ℝ)
  obtain ⟨S,hS,hA⟩ := small_cover (A := A) (by omega : 1 ≤ 2*l)
    (Finset.filter_subset _ (cube o (L*(2*l)))) (by
      intro x hx z hz
      have h₁ := (Finset.mem_filter.mp hx).2
      have h₂ := (Finset.mem_filter.mp hz).2
      rw [Nat.cast_mul,Nat.cast_ofNat]
      linarith only [h₁,h₂,dist_triangle_right x z y])
  have he := cell_sum o (2*l) S f
  rw [ballMass,← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hA ?_).trans
    (he.le.trans ((Finset.sum_le_sum (fun i _ => hc i)).trans ?_))
  · intro x hx _
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact hf _ (child_cube_subset o _ i hi)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
