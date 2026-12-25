module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Gram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Act
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block

/-! The fourth Schatten norm and the operator norm of a table as a matrix. The fourth
norm is multiplicative for tensor products like the operator norm, so the mean of a product of
two corrected tables has the same bound in it, slow/start.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (joint)

section Matrix

variable {α β : Type} [Fintype α] [Fintype β]

/-- The bilinear bound is the bound of the largest singular value. -/
theorem bound_iff_top [DecidableEq β] {M : α → β → ℝ} {c : ℝ} :
    Bound M c ↔ 0 ≤ c ∧ Schatten.top (Matrix.of M) ≤ c := by
  have e (f : β → ℝ) : dotProduct (Matrix.mulVec (Matrix.of M) f) (Matrix.mulVec (Matrix.of M) f) =
      size (fun p => ∑ q, M p q * f q) ^ 2 := by
    rw [size_sq]; exact sum_congr rfl fun p _ => (sq _).symm
  have e' (f : β → ℝ) : dotProduct f f = size f ^ 2 := by
    rw [size_sq]; exact sum_congr rfl fun p _ => (sq _).symm
  constructor
  · refine fun h => ⟨h.1, Schatten.top_le_of_form h.1 _ fun f => ?_⟩
    rw [e, e', ← mul_pow]
    exact pow_le_pow_left₀ (size_nonneg _) (h.transpose.image f) 2
  · rintro ⟨h0, h⟩
    refine (bound_of_image (M := fun q p => M p q) h0 fun f => ?_).transpose
    have := Schatten.form_le_of_top h0 _ h f
    rw [e, e', ← mul_pow] at this
    exact (pow_le_pow_iff_left₀ (size_nonneg _) (mul_nonneg h0 (size_nonneg _)) two_ne_zero).1 this

/-- A bound of the fourth Schatten norm. -/
def Four (M : α → β → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ size (fun q : β × β => ∑ p, M p q.1 * M p q.2) ≤ c ^ 2

theorem four_iff [DecidableEq β] {M : α → β → ℝ} {c : ℝ} :
    Four M c ↔ 0 ≤ c ∧ Schatten.norm 4 (Matrix.of M) ≤ c := by
  have e : Schatten.norm 4 (Matrix.of M) ^ 2 = size (fun q : β × β => ∑ p, M p q.1 * M p q.2) := by
    refine (pow_left_inj₀ (sq_nonneg _) (size_nonneg _) two_ne_zero).1 ?_
    rw [← pow_mul, size_sq, Fintype.sum_prod_type]
    exact Schatten.norm_four_pow _
  refine and_congr_right fun h0 => ?_
  rw [← e]
  exact pow_le_pow_iff_left₀ (Schatten.norm_nonneg _ _) h0 two_ne_zero

theorem size_column (M : α → β → ℝ) :
    size (fun q => size fun p => M p q) = size fun p : α × β => M p.1 p.2 := by
  rw [← size_swap fun p : α × β => M p.1 p.2]
  exact size_row fun p : β × α => M p.2 p.1

/-- The fourth Schatten norm. -/
theorem isCross_four : IsCross @Four where
  equiv {α β α' β'} _ _ _ _ M c h e f := by
    refine ⟨h.1, le_of_eq_of_le ?_ h.2⟩
    rw [← size_equiv (f.prodCongr f)]
    congr 1
    ext q
    exact Equiv.sum_comp e fun p => M p (f q.1) * M p (f q.2)
  one := by
    intro α β _ _ _ _
    refine ⟨zero_le_one, ?_⟩
    simp [size]
  prod {α β α' β'} _ _ _ _ M M' c c' h h' := by
    refine ⟨mul_nonneg h.1 h'.1, ?_⟩
    rw [mul_pow]
    refine le_of_eq_of_le ?_ (mul_le_mul h.2 h'.2 (size_nonneg _) (sq_nonneg c))
    rw [← size_prod, ← size_equiv (Equiv.prodProdProdComm β β' β β')]
    congr 1
    ext q
    rw [Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun p' _ => by
      simp only [Equiv.prodProdProdComm_apply]; ring
  add {α β} _ _ M M' c c' h h' := by
    classical
    obtain ⟨h0, h⟩ := four_iff.1 h
    obtain ⟨h0', h'⟩ := four_iff.1 h'
    exact four_iff.2 ⟨add_nonneg h0 h0',
      (Schatten.norm_add_le (by norm_num) (Matrix.of M) (Matrix.of M')).trans (add_le_add h h')⟩
  zero := by
    intro α β _ _
    exact ⟨le_rfl, by simp [size]⟩
  square {α β} _ _ M := by
    refine ⟨size_nonneg _, ?_⟩
    rw [← size_column, sq, ← size_prod]
    exact size_mono fun q => abs_sum_le _ _

end Matrix

variable {Ω V I I' : Type} [DecidableEq I] [DecidableEq I'] [Fintype V] [Fintype I] [Fintype I']
  [DecidableEq V]

/-- The fourth Schatten norm of the mean of a product of two tables. The blocks with slots on
both sides count with their fourth norm, and the remaining table with its square norm. -/
theorem gram_four (p : ℕ → Prop) [DecidablePred p] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ)
    {E' : (Ω → ℝ) → ℝ} (h : ∀ x : I ⊕ I' → V, Linear E' fun i => Q (x i))
    {c : Series (I ⊕ I') ℝ} (h0 : ∀ A, 0 ≤ c A) (hc : ∀ A, ¬ Within Sum.isLeft A → p #A →
      Schatten.norm 4 (Matrix.of (bend (fun i : {i // i ∈ A} => i.1.isLeft = true)
        (joint E Q))) ≤ c A) :
    Schatten.norm 4 (Matrix.of fun (y : I → V) (z : I' → V) =>
        E' fun ω => removed p E Q y ω * removed p E Q z ω) ≤
      ∑ S : Finset (I ⊕ I'), size (fun x : {i // i ∈ S} → V => E' (removed p E Q x)) *
        expo (cross Sum.isLeft (level p c)) Sᶜ :=
  (four_iff.1 (isCross_four.gram p E Q h fun A w k => four_iff.2 ⟨h0 A, hc A w k⟩)).2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
