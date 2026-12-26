module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Cover
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Stack
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Opposite

/-! Two orientations of a low coefficient times a current matrix, after separating the
endpoints of the slots. The base costs are supplied either by a common pair of diagonal
majorants or by the gain on windows of the old slots. See positive/insert.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Old Level NewGain SumGain RowOn observed insertion otherTable)

variable {O C V : Type} [Fintype O] [DecidableEq O] [Fintype C] [DecidableEq C]
  [Fintype V] [DecidableEq V] {K n d : ℕ}

/-- Observation rows on the side opposite the inserted positions. -/
theorem opposite_eq (Λ : Scale V) [NeZero d] (t : Bool) (X : Matrix O (Fin d → Slot V K) ℝ)
    (Y : O → Matrix (Old (Slot V K) n) C ℝ) :
    norm 4 (pile fun o => (select Λ d t (X o) (Y o))ᵀ) =
      norm 4 (observed (insertion (fine K Λ) (choose d t) (otherTable X fun o => (Y o)ᵀ))) := by
  have he : observed (insertion (fine K Λ) (choose d t) (otherTable X fun o => (Y o)ᵀ)) =
      (pile fun o => (select Λ d t (X o) (Y o))ᵀ)ᵀ.submatrix (Equiv.punitProd _) id := rfl
  rw [he,Insert.norm_rows,Schatten.norm_transpose (by norm_num)]

/-- Unmarked low tensor on the same side as the observation. -/
theorem same_low {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {K n r₀ ℓ : ℕ}, Λ.A = A →
      Insert.Ranks (fine K Λ) d n r₀ ℓ → ∀ (t : Bool)
      {X : Matrix O (Fin d → Slot V K) ℝ} {Y : O → Matrix (Old (Slot V K) n) C ℝ} {α η : ℝ},
      NewGain (fine K Λ) r₀ ℓ 2 X α (2*((d:ℝ)+3)) → Cover Y η → Level (fun o => Y o) →
        norm 4 (pile fun o => select Λ d t (X o) (Y o)) ≤
          D * ((Λ.v^d)⁻¹ * √((r₀:ℝ)^d) * (α * η)) := by
  obtain ⟨D,hD,h⟩ := Insert.same_new hA d
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ K n r₀ ℓ} hΛ hr t {X Y α η} hX hY hs => ?_⟩
  obtain ⟨F,M,N,hF,rfl,hη⟩ := hY
  have hv := Λ.v_pos
  have hα := (norm_nonneg _ _).trans hX.1
  refine (h (Λ := fine K Λ) hΛ hr (choose d t) hF le_rfl le_rfl hs hX).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hη hα)
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg hv.le d)) (Real.sqrt_nonneg _))) hD.le

/-- Unmarked low tensor on the opposite side. -/
theorem opposite_low {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {K n r₀ ℓ : ℕ}, Λ.A = A →
      Insert.Ranks (fine K Λ) d n r₀ ℓ → ∀ (t : Bool)
      {X : Matrix O (Fin d → Slot V K) ℝ} {Y : O → Matrix (Old (Slot V K) n) C ℝ} {α η : ℝ},
      SumGain (fine K Λ) r₀ ℓ X α (((d:ℝ)+3)/2) → Cover Y η → Level (fun o => Y o) →
        norm 4 (pile fun o => (select Λ d t (X o) (Y o))ᵀ) ≤
          D * ((Λ.v^d)⁻¹ * √((r₀:ℝ)^d) * (α * η)) := by
  obtain ⟨D,hD,h⟩ := Insert.other_price hA d
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ K n r₀ ℓ} hΛ hr t {X Y α η} hX hY hs => ?_⟩
  obtain ⟨F,M,N,hF,h₁,hη⟩ := hY.transpose
  have hv := Λ.v_pos
  have hα := (norm_nonneg _ _).trans hX.1
  have h₂ (o) : (Y o)ᵀ = (F o).toBlocks₂₁ := congrFun h₁ o
  have h₃ : Level (fun o y c => (F o).toBlocks₂₁ c y) := by
    simp only [← h₂,transpose_apply]
    exact hs
  rw [opposite_eq, h₁]
  refine (h (Λ := fine K Λ) hΛ hr (choose d t) hF hX.1 le_rfl le_rfl h₃ (.inl hX)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hη hα)
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg hv.le d)) (Real.sqrt_nonneg _))) hD.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
