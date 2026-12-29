module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Twin
import Mathlib.Tactic.FinCases

/-! A four-site entry pays only for two moving diagonals. All
remaining pairs meet both supports and stay uniformly separated. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer

open scoped Topology

variable {s α : ℝ}

namespace Zone

variable (Z : Zone)

theorem quad_good (u : ↥Z.clear) : Good (four u.val) := by
  have hp := Z.valid _ u.property.1.1
  have hq := Z.valid _ u.property.1.2
  have he : four u.val = Fin.append (two u.val.1) (two u.val.2) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  refine ⟨Fin.append_injective_iff.mpr ⟨hp.1,hq.1,?_⟩,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact u.property.2.1
    · exact Z.separated u.property.1.1.1 u.property.1.2.2
    · exact (Z.separated u.property.1.2.1 u.property.1.1.2).symm
    exact u.property.2.2
  · intro i
    change Fin (2+2) at i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hp.2.1 i
    | right i => rw [Fin.append_right]; exact hq.2.1 i
  · intro i
    change Fin (2+2) at i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hp.2.2 i
    | right i => rw [Fin.append_right]; exact hq.2.2 i

def costs (α : ℝ) (u : Location × Location) : Fin 4 → ℝ :=
  ![(gap α u.1.1 u.2.1)⁻¹,(gap α u.1.2 u.2.2)⁻¹,1,1]

private theorem costs_paid {M : ℝ} (hM : 1 ≤ M) {u : Location × Location}
    (h : ∀ p ∈ ({u.1,u.2} : Set Location), ∀ q ∈ ({u.1,u.2} : Set Location),
      gap α p.1 q.2 ≤ M) :
    Sized α M (four u) (costs α u) := by
  have hg (x y) : 0 < gap α x y := zero_lt_one.trans_le (gap_one ..)
  have hp (i) : 0 < costs α u i := by
    fin_cases i
    · exact inv_pos.mpr (hg ..)
    · exact inv_pos.mpr (hg ..)
    · exact one_pos
    exact one_pos
  have hl (i) : costs α u i ≤ 1 := by
    fin_cases i
    · exact inv_le_one_of_one_le₀ (gap_one ..)
    · exact inv_le_one_of_one_le₀ (gap_one ..)
    · exact le_rfl
    exact le_rfl
  have hc (i j) (he : gap α (four u i) (four u j) ≤ M) :
      costs α u i * costs α u j * gap α (four u i) (four u j) ≤ M :=
    (mul_le_of_le_one_left (hg _ _).le
      ((mul_le_of_le_one_left (hp j).le (hl i)).trans (hl j))).trans he
  have hs (i j) (he : gap α (four u i) (four u j) ≤ M) :
      costs α u j * costs α u i * gap α (four u j) (four u i) ≤ M := by
    rw [mul_comm (costs α u j),swap_gap]
    exact hc i j he
  have h₀ (x y : Point 2) : (gap α x y)⁻¹ * 1 * gap α x y ≤ M := by
    rw [mul_one,inv_mul_cancel₀ (hg x y).ne']
    exact hM
  have h₁ (x y : Point 2) : 1 * (gap α x y)⁻¹ * gap α y x ≤ M := by
    rw [one_mul,swap_gap α y,inv_mul_cancel₀ (hg x y).ne']
    exact hM
  have h₁₁ := h u.1 (by simp) u.1 (by simp)
  have h₁₂ := h u.1 (by simp) u.2 (by simp)
  have h₂₁ := h u.2 (by simp) u.1 (by simp)
  have h₂₂ := h u.2 (by simp) u.2 (by simp)
  refine ⟨hp,hl,?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hc _ _ h₁₁
  · exact h₀ _ _
  · exact hc _ _ h₁₂
  · exact hs _ _ h₁₁
  · exact (hij rfl).elim
  · exact hs _ _ h₂₁
  · exact h₀ _ _
  · exact h₁ _ _
  · exact hc _ _ h₂₁
  · exact (hij rfl).elim
  · exact hc _ _ h₂₂
  · exact hs _ _ h₁₂
  · exact h₁ _ _
  · exact hs _ _ h₂₂
  exact (hij rfl).elim

def quad (α : ℝ) (b : Bool) : Track α ↥Z.clear where
  n := 4
  q := signs4 b
  z u := four u.val
  continuous := continuous_four.comp continuous_subtypeVal
  good u := Z.quad_good u
  range := by
    refine ⟨_,Z.points_compact,Z.points_good,?_⟩
    intro u i
    have h₁ := Z.in_points _ u.property.1.1
    have h₂ := Z.in_points _ u.property.1.2
    fin_cases i
    · exact h₁ 0
    · exact h₁ 1
    · exact h₂ 0
    exact h₂ 1
  d u := costs α u.val
  paid := by
    obtain ⟨M,hM,hm⟩ := Z.pair_bound α
    refine ⟨M,hM,fun u => costs_paid hM ?_⟩
    have hu : ({u.val.1,u.val.2} : Set Location) ⊆ Z.site :=
      Set.insert_subset u.property.1.1 (Set.singleton_subset_iff.mpr u.property.1.2)
    exact fun _ hp _ hq => hm _ (hu hp).1 _ (hu hq).2

@[simp] theorem quad_fee (α : ℝ) (b : Bool) (u : ↥Z.clear) :
    (Z.quad α b).fee u =
      gap α u.val.1.1 u.val.2.1 * gap α u.val.1.2 u.val.2.2 := by
  change (∏ i, costs α u.val i)⁻¹ = _
  simp [Fin.prod_univ_four,costs]
  exact mul_comm ..

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
