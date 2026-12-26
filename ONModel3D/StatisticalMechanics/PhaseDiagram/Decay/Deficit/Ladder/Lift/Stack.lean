module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Multiply

/-! The endpoint contractions and the window estimates with the observation appended to
the row. See positive/insert.md, (2) and the drift with an observed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Old Active oldLabel FlowOn)

variable {O R R' C V : Type} [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
  [Fintype R'] [DecidableEq R'] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]

/-- Stacking the observations as rows. -/
def pile (Y : O → Matrix R C ℝ) : Matrix (O × R) C ℝ := Matrix.of fun p a => Y p.1 p.2 a

omit [DecidableEq R'] in
theorem norm_pile_mul {A : Matrix R' R ℝ} (hA : top A ≤ 1) (Y : O → Matrix R C ℝ) :
    norm 4 (pile fun j => A * Y j) ≤ norm 4 (pile Y) := by
  let B := Matrix.of fun (p : O × R') (q : O × R) => if p.1 = q.1 then A p.2 q.2 else 0
  have hB : top B ≤ 1 := (Insert.top_observed_act A).trans hA
  have h₁ : (pile fun j => A * Y j) = B * pile Y := by
    ext p a
    simp only [pile,B,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,zero_mul,
      sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,ite_true]
  rw [h₁]
  exact (norm_mul_le_top (by norm_num) _ _).trans (mul_le_of_le_one_left (norm_nonneg _ _) hB)

omit [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem pile_add (Y Z : O → Matrix R C ℝ) :
    pile (fun j => Y j + Z j) = pile Y + pile Z := rfl

omit [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem pile_sum {ι : Type} [Fintype ι] (Y : ι → O → Matrix R C ℝ) :
    pile (fun j => ∑ i, Y i j) = ∑ i, pile (Y i) := by
  ext p a
  simp only [pile,of_apply,Matrix.sum_apply]

variable {K J ℓ : ℕ} (site : Fin K → V) (m J : ℕ) (Λ : Scale V)

/-- Stopped weighted observations, with arbitrary values in the columns. -/
def pulse (I : Option (Set V)) (F : Fin K → Entry V → C → ℝ) :
    Matrix (Fin K × Cell J K V) C ℝ :=
  pile fun j : Fin K => cellRows site m J Λ I j (F j)

/-- Observations transferred to independent row endpoints. -/
def stream (I : Option (Set V)) (F : Fin K → Entry V → C → ℝ) :
    Matrix (Fin K × Old (Slot V K) (J+1)) C ℝ :=
  pile fun j : Fin K => rows site m Fin.val Λ I j (F j)

theorem norm_stream (I : Option (Set V)) (F : Fin K → Entry V → C → ℝ) :
    norm 4 (stream site m J Λ I F) ≤ norm 4 (pulse site m J Λ I F) := by
  simp only [stream,rows_old]
  exact norm_pile_mul (top_old site m J) (fun j : Fin K => cellRows site m J Λ I j (F j))

theorem norm_stream_part {F : Fin K → Entry V → C → ℝ} (hF : ∀ j, Symmetric (F j))
    (w : ℕ) (s : Fin 2) (t : Fin ((fine K Λ).T / w + 4)) (ht : Active (fine K Λ) w t) :
    norm 4 (rowPart (fun p : Fin K × Old (Slot V K) (J+1) => oldLabel (fine K Λ) w s p.2)
      t (stream site m J Λ none F)) ≤ norm 4 (pulse site m J Λ (some (band Λ w t)) F) := by
  let e := Equiv.prodCongr (Equiv.refl (Fin K)) (move (V := V) (K := K) (n := J+1) s.val)
  let Z := stream site m J Λ (some (band Λ w t)) F
  have h₁ : rowPart (fun p : Fin K × Old (Slot V K) (J+1) => oldLabel (fine K Λ) w s p.2)
      t (stream site m J Λ none F) =
      rowPart (fun p : Fin K × Old (Slot V K) (J+1) => decide (s.val < p.2.1.val)) true
        (Z.submatrix e id) := by
    ext p c
    exact congrArg (fun M => M p.2 c) (old_part site m Λ J p.1 (hF p.1) w s t ht)
  rw [h₁]
  refine (norm_rowPart_le _ _ _).trans ?_
  rw [Insert.norm_rows]
  exact norm_stream _ _ _ _ _ _

theorem flowOn_of_bands {F : Fin K → Entry V → C → ℝ} (hF : ∀ j, Symmetric (F j))
    {η e : ℝ} (h : Bands Λ ℓ (fun I => pulse site m J Λ I F) η e) :
    FlowOn (fine K Λ) (rankBase Λ) ℓ (stream site m J Λ none F) η e := by
  refine ⟨(norm_stream site m J Λ none F).trans h.1,fun i hi s t ht => ?_⟩
  exact (norm_stream_part site m J Λ hF _ s t ht).trans (h.2 i hi t ht)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
