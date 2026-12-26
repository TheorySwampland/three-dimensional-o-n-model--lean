module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Active
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Pair
import Mathlib.Algebra.Order.Star.Real

/-! The actual maximum of the old row restrictions, common to the estimates for either low
factor. It can be bounded by a diagonal majorant or by all the first-slot marks. A missing
slot contributes nothing to the pairing. See positive/insert.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [Fintype C] [DecidableEq C]
  {b n r₀ m i : ℕ} {Λ : Scale V} {α η E : ℝ} {X : Matrix O (Fin b → V) ℝ}
  {W : O → Matrix (Old V n) C ℝ}

/-- Maximum row cost, also defined for the empty family. -/
def peak (Λ : Scale V) (W : O → Matrix (Old V n) C ℝ) (r₀ i : ℕ) (s : Fin 2)
    (t : Fin (Λ.T / width Λ (r₀*2^i) + 4)) : ℝ :=
  sSup (Set.insert 0 (Set.range fun o =>
    norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (W o))))

omit [DecidableEq V] in
theorem peak_nonneg (s : Fin 2) (t) : 0 ≤ peak Λ W r₀ i s t :=
  le_csSup ((Set.finite_range _).insert _).bddAbove (Set.mem_insert _ _)

omit [DecidableEq V] in
theorem row_le_peak (s : Fin 2) (o : O) (t) :
    norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (W o)) ≤ peak Λ W r₀ i s t :=
  le_csSup ((Set.finite_range _).insert _).bddAbove (Set.mem_insert_of_mem _ ⟨o,rfl⟩)

omit [DecidableEq V] [Fintype O] in
theorem peak_le (s : Fin 2) (t) (hη : 0 ≤ η)
    (h : ∀ o, norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (W o)) ≤ η) :
    peak Λ W r₀ i s t ≤ η := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl | ⟨o,rfl⟩)
  · exact hη
  · exact h o

theorem pairSum_mono {w : ℕ} {B B' : Fin (Λ.T / w + 4) → ℝ} (a : Fin b) (δ : Fin 3)
    (hB : ∀ t, 0 ≤ B t) (h : ∀ t, Active Λ w t → B t ≤ B' t) :
    pairSum Λ w X a δ B ≤ pairSum Λ w X a δ B' := by
  refine Real.sqrt_le_sqrt (sum_le_sum fun t _ => ?_)
  by_cases ht : Active Λ w t
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hB t) (h t ht) 2) (sq_nonneg _)
  · have h₁ : columnPart (newLabel Λ w a δ) t X = 0 := by
      ext o x
      have hne : newLabel Λ w a δ x ≠ t := fun he => ht (he ▸ new_active Λ w a δ x)
      rw [columnPart_apply,ite_eq_right hne]; rfl
    rw [h₁,Schatten.norm_zero (by norm_num)]
    simp

theorem pair_peak_max (hX : norm 2 X ≤ α) (hη : 0 ≤ η) (hW : ∀ o, RowOn Λ r₀ m (W o) η E)
    (hi : i < m) (s : Fin 2) (a : Fin b) (δ : Fin 3) :
    pairSum Λ (width Λ (r₀*2^i)) X a δ (peak Λ W r₀ i s) ≤ α * η * decay r₀ i E := by
  have hα := (norm_nonneg _ _).trans hX
  have hd := mul_nonneg hη (decay_nonneg r₀ i E)
  refine (pairSum_mono (B' := fun _ => η * decay r₀ i E) a δ (peak_nonneg s)
    fun t ht => peak_le s t hd fun o => (hW o).2 i hi s t ht).trans ?_
  let l := newLabel Λ (width Λ (r₀*2^i)) a δ
  have h₁ : ∑ t, norm 4 (columnPart l t X) ^ 2 ≤ α^2 :=
    ((sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _ _) (norm_four_le_two _) 2).trans
      (sum_columnPart_two l X).le).trans (pow_le_pow_left₀ (norm_nonneg _ _) hX 2)
  rw [pairSum,mul_assoc,← sum_mul]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hα hd,by rw [mul_pow α]
                                                  exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)⟩

omit [Fintype O] in
theorem peak_oldBound {F : O → Matrix (C ⊕ Old V n) (C ⊕ Old V n) ℝ}
    {CX : Matrix (Old V n) (Old V n) ℝ} {CY : Matrix C C ℝ}
    (hF : Corner F CX CY) (s : Fin 2) (t) :
    peak Λ (fun o => (F o).toBlocks₂₁) r₀ i s t ≤ oldBound Λ CX (norm 4 CY) r₀ i s t :=
  peak_le s t (Real.sqrt_nonneg _) fun o => row_oldBound hF le_rfl _ _ _ o t

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
