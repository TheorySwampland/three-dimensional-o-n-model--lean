module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Mode
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Current

/-! The minimum cost of a common upper matrix on a finite prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open Schatten Finset Matrix


variable {ι : Type} [Fintype ι] [DecidableEq ι] {k l : ℕ}
  {A B : ℕ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ}

/-- Costs allowed for domination through time `k`, inclusive. -/
def bounds (A : ℕ → Matrix ι ι ℝ) (k : ℕ) : Set ℝ :=
  {x | ∃ D : Matrix ι ι ℝ, D.PosSemidef ∧ (∀ j ≤ k, Below (A j) D) ∧ √(norm 4 D) ≤ x}

def common (A : ℕ → Matrix ι ι ℝ) (k : ℕ) : ℝ := sInf (bounds A k)

theorem bounds_nonempty (h : ∀ j, (A j).PosSemidef) (k : ℕ) : (bounds A k).Nonempty := by
  refine ⟨_,∑ j ∈ range (k+1), A j,posSemidef_sum _ (fun j _ => h j),fun j hj => ?_,le_rfl⟩
  rw [Below,← sum_erase_eq_sub (mem_range.mpr (Nat.lt_succ_of_le hj))]
  exact posSemidef_sum _ fun i _ => h i

theorem bounds_nonneg {x : ℝ} (h : x ∈ bounds A k) : 0 ≤ x := by
  obtain ⟨D,_,_,hD⟩ := h
  exact (Real.sqrt_nonneg _).trans hD

theorem common_nonneg (A : ℕ → Matrix ι ι ℝ) (k : ℕ) : 0 ≤ common A k :=
  Real.sInf_nonneg fun _ => bounds_nonneg

theorem common_le (h : D.PosSemidef) (ha : ∀ j ≤ k, Below (A j) D) :
    common A k ≤ √(norm 4 D) :=
  csInf_le (show BddBelow (bounds A k) from ⟨0,fun _ => bounds_nonneg⟩) ⟨D,h,ha,le_rfl⟩

theorem common_congr (h : ∀ j ≤ k, A j = B j) : common A k = common B k := by
  have h₁ : bounds A k = bounds B k := by
    ext x
    unfold bounds
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun D => and_congr_right fun _ => and_congr_left fun _ =>
      forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [h j hj]
  rw [common,h₁,common]

theorem common_mono (h : ∀ j, (A j).PosSemidef) (hk : k ≤ l) : common A k ≤ common A l := by
  refine le_csInf (bounds_nonempty h l) fun x hx => ?_
  obtain ⟨D,hD,h₁,h₂⟩ := hx
  exact (common_le hD (fun j hj => h₁ j (hj.trans hk))).trans h₂

/-- Use an arbitrarily small positive margin. If the stop is immediate, take zero. -/
theorem common_before (h : ∀ j, (A j).PosSemidef) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ D : Matrix ι ι ℝ, D.PosSemidef ∧ (∀ j < k, Below (A j) D) ∧
      √(norm 4 D) ≤ common A k + u ∧
      (∀ a : ℝ, (∀ j < k, common A j ≤ a) → 0 ≤ a → √(norm 4 D) ≤ a + u) := by
  cases k with
  | zero =>
    refine ⟨0,PosSemidef.zero,fun _ h => by omega,?_,?_⟩
    · rw [Schatten.norm_zero (by norm_num),Real.sqrt_zero]
      exact add_nonneg (common_nonneg A 0) hu.le
    · intro a _ ha
      rw [Schatten.norm_zero (by norm_num),Real.sqrt_zero]
      exact add_nonneg ha hu.le
  | succ k =>
    obtain ⟨x,⟨D,hD,h₁,h₂⟩,h₃⟩ := exists_lt_of_csInf_lt (bounds_nonempty h k)
      (lt_add_of_pos_right (common A k) hu)
    have h₄ : √(norm 4 D) ≤ common A k + u := h₂.trans h₃.le
    exact ⟨D,hD,fun j hj => h₁ j (Nat.le_of_lt_succ hj),
      h₄.trans (add_le_add_left (common_mono h (Nat.le_succ k)) _),
      fun a ha _ => h₄.trans (add_le_add_left (ha k (Nat.lt_succ_self k)) _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
