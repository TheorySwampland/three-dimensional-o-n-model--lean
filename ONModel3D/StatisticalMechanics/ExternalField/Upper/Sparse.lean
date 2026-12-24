module

public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Reading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! Sparse translates deep inside a free cube. Their positions come
from a packing by large cubes, and every product of window factors is at
most a power of a number close to the limiting expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Upper

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+}

open PhaseDiagram PhaseDiagram.Pressure
open XY.Current (Packing)

variable {S Λ T : Finset Site} {z l : Profile N}

theorem abs_coordinate_le_length (x : Site) (i : Fin 3) : |(x i : ℝ)| ≤ length x :=
  Finset.single_le_sum (f := fun i => |(x i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem mem_box_of_length {x : Site} {M : ℕ} (h : length x ≤ M) : x ∈ box M := by
  rw [box_mem_iff]
  intro i
  have hi := abs_le.mp ((abs_coordinate_le_length x i).trans h)
  exact ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩

/-- Positions of the packed translates. -/
def positions {V : Finset Site} (P : Packing V) (n : ℕ) : Finset Site :=
  Finset.univ.map ⟨P.shift n,P.injective n⟩

theorem positions_card {V : Finset Site} (P : Packing V) (n : ℕ) :
    (positions P n).card = P.count n := by
  rw [positions,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem positions_window {V : Finset Site} (P : Packing V) (n : ℕ) {x : Site}
    (hx : x ∈ positions P n) : move x V ⊆ P.inner n := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  exact P.window_subset n i

theorem positions_separated {M : ℕ} (P : Packing (box M)) (n : ℕ) {x y : Site}
    (hx : x ∈ positions P n) (hy : y ∈ positions P n) (h : x ≠ y) :
    (M : ℝ) ≤ length (x-y) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
  change (M : ℝ) ≤ length (P.shift n i - P.shift n j)
  by_contra! hl
  have hij : i ≠ j := fun he => h (congrArg _ he)
  have h0 : (0 : Site) ∈ box M := by simp [box_mem_iff]
  have h₁ := (mem_move (P.shift n i) 0).mpr h0
  have h₂ := (mem_move (P.shift n j) _).mpr (mem_box_of_length hl.le)
  rw [add_zero] at h₁
  rw [add_sub_cancel] at h₂
  exact Finset.disjoint_left.mp (P.disjoint n hij) h₁ h₂

/-- The decoupling bound for one finite family of positions. -/
theorem expectation_prod_le {β h p δ : ℝ} (e : Fin N) (hz : ∀ x ∉ S, z x = 0)
    (hl : ∀ x ∉ S, l x = 0) (hs : ∀ x ∈ T, move x S ⊆ Λ)
    (hd : pressure β Λ (axial e h + ∑ x ∈ T, moved x z) (∑ x ∈ T, moved x l) -
      pressure β Λ (axial e h) 0 ≤ ∑ x ∈ T, (gain β e h Λ (moved x z) (moved x l) + δ))
    (hg : ∀ x ∈ T, |gain β e h Λ (moved x z) (moved x l) - p| ≤ δ) (σ : SpinConfiguration N) :
    fieldExpectation β (unit e) h Λ 0
        (fun η => ∏ x ∈ T, windowTest S z l (shift x (fillRegion Λ σ η))) ≤
      Real.exp (p + 2 * δ) ^ T.card := by
  rw [expectation_prod β e h hz hl hs,← Real.exp_natCast_mul,Real.exp_le_exp]
  refine hd.trans ((Finset.sum_le_card_nsmul T _ (p + 2 * δ) fun x hx => ?_).trans_eq
    (nsmul_eq_mul _ _))
  linarith [(abs_le.mp (hg x hx)).2]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Upper
end
