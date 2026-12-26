module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Operator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Window

/-! One multiplication with a marked low tensor, on the original endpoint space and with
arbitrary columns. The old matrix is only required on the ordinary first-slot marks.
See deficit.md, the pure extra-signal terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale NewGain RowOn oneRow width decay)

variable {V C R : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype R] [DecidableEq R] {K J ℓ d : ℕ} (site : Fin K → V) (m : ℕ) (Λ : Scale V)

/-- Gain of a family on the marks that correspond to old windows. -/
def Bands (Λ : Scale V) (ℓ : ℕ) (Y : Option (Set V) → Matrix R C ℝ) (η e : ℝ) : Prop :=
  norm 4 (Y none) ≤ η ∧ ∀ i < ℓ, ∀ t : ℕ, t < Λ.T / width Λ (rankBase Λ * 2^i) + 3 →
    norm 4 (Y (some (band Λ (width Λ (rankBase Λ * 2^i)) t))) ≤ η * decay (rankBase Λ) i e

theorem norm_rows_le (J : ℕ) (j : Fin K) (I : Option (Set V)) (G : Entry V → C → ℝ) :
    norm 4 (rows site m (Fin.val : Fin (J+1) → ℕ) Λ I j G) ≤ norm 4 (cellRows site m J Λ I j G) := by
  rw [rows_old]
  exact (norm_mul_le_top (by norm_num) _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _ _) (top_old _ _ _))

theorem rowOn_of_bands (J : ℕ) (j : Fin K) {G : Entry V → C → ℝ} (hG : Symmetric G)
    {η e : ℝ} (h : Bands Λ ℓ (fun I => cellRows site m J Λ I j G) η e) :
    RowOn (fine K Λ) (rankBase Λ) ℓ (old site m J Λ j G) η e := by
  refine ⟨(norm_rows_le site m Λ J j none G).trans h.1,fun i hi s t ht => ?_⟩
  exact (norm_old_part site m Λ J j hG _ s t ht).trans (h.2 i hi t ht)

/-- The low matrix without a mark and with a mark, at a single step. -/
def LowGain (j : Fin K) (ℓ : ℕ) (I : Option (Set V)) (U : (Fin d → V) → ℝ)
    (α α' : ℝ) : Prop :=
  NewGain (fine K Λ) (rankBase Λ) ℓ 2 (oneRow (tagged site m j none U)) α (2*((d:ℝ)+3)) ∧
  norm 2 (oneRow (tagged site m j I U)) ≤ α'

theorem norm_return_le {Q : Type} [Fintype Q] [DecidableEq Q] {B : Matrix R Q ℝ} (hB : top B ≤ 1) {Y Z : Matrix R C ℝ}
    {a b c : ℝ} (hY : norm 4 Y ≤ c * a) (hZ : norm 4 Z ≤ c * b) :
    norm 4 (Bᵀ * (Z + Y)) ≤ c * (a+b) := by
  have h₁ : top Bᵀ ≤ 1 := (top_transpose _).trans_le hB
  refine (norm_mul_le_top (by norm_num) _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _ _) h₁).trans ((norm_add_le (by norm_num) _ _).trans ?_)
  rw [add_comm a,mul_add]
  exact add_le_add hZ hY

/-- Inserting one homogeneous factor with an optional mark. -/
theorem norm_cell_add {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) : ∃ D, 0 < D ∧
    ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      {Λ : Scale V} {K J ℓ : ℕ}, Λ.A = A → RankPlan Λ J ℓ →
      ∀ (site : Fin K → V) (m : ℕ) (j : Fin K) (I : Option (Set V))
      {U : (Fin d → V) → ℝ} {G F : Entry V → C → ℝ} {α α' η η' : ℝ},
      Adds U G F → Symmetric G → LowGain site m Λ j ℓ I U α α' →
      Bands Λ ℓ (fun I => cellRows site m J Λ I j G) η (((d:ℝ)+3)/2) →
      norm 4 (cellRows site m J Λ I j G) ≤ η' →
      norm 4 (cellRows site m J Λ I j F) ≤ D * price Λ * (α * η' + α' * η) := by
  obtain ⟨D,hD,h⟩ := norm_select hA d hd
  refine ⟨D,hD,fun {V C} _ _ _ _ {Λ K J ℓ} hΛ hR site m j I {U G F α α' η η'} hF hG hU hB hI => ?_⟩
  have h₁ := rowOn_of_bands site m Λ J j hG hB
  have h₂ := h hΛ hR false hU.1.1 ((norm_rows_le site m Λ J j I G).trans hI)
    (rows_level site m Λ J I j hG) (.inl hU.1)
  have h₃ := h hΛ hR true hU.2 h₁.1 (rows_level site m Λ J none j hG) (.inr h₁)
  rw [cell_select site m J Λ I j hF,Fintype.sum_bool]
  simp only [← rows_old,tag, Bool.false_eq_true, Bool.not_true,Bool.not_false,ite_false,ite_true]
  exact norm_return_le (top_out site m J d) h₂ h₃

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
