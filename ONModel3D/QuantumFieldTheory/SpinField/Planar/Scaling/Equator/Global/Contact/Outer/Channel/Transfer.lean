module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Product
import UniqueCFT.Entropy.MatrixTraceRestriction
import Mathlib.Tactic.Positivity

/-! A finite record gives a fixed-length tensor expansion of each
pulled test. The bound on its factors is independent of the source. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Filter Matrix UniqueCFT.Entropy.Kosaki
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

private theorem single_norm (i j : A) : ‖single i j (1 : ℝ)‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change (∑ k, (single i j (1 : ℝ) *ᵥ v.ofLp) k ^ 2) ≤ ∑ k, v k ^ 2
  rw [single_mulVec_eq, one_mul]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)

private theorem entry_norm (X : Matrix A A ℝ) (i j : A) : |X i j| ≤ ‖X‖ := by
  have h := UniqueCFT.Entropy.Mutual.sq_mulVec_le X (Pi.single j 1)
  have he : (∑ k : A, (Pi.single j (1 : ℝ) k) ^ 2) = (1 : ℝ) := by
    simp [Pi.single_apply, ite_pow]
  rw [mulVec_single_one, he, mul_one] at h
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (fun k _ => sq_nonneg (X k j)) (Finset.mem_univ i)).trans h

private theorem pull_sum {n : ℕ} (c : Channel A B) (X : Fin n → Matrix B B ℝ) :
    c.pull (∑ j, X j) = ∑ j, c.pull (X j) := by
  simp only [pull, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

private theorem pull_smul (c : Channel A B) (r : ℝ) (X : Matrix B B ℝ) :
    c.pull (r • X) = r • c.pull X := by
  simp only [pull, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem pull_as_pack (c : Channel A B) (d : Channel C D) (X : Matrix (B × D) (B × D) ℝ) :
    ∃ (f : Fin (Fintype.card ((B × D) × (B × D))) → Matrix A A ℝ)
      (g : Fin (Fintype.card ((B × D) × (B × D))) → Matrix C C ℝ),
      (∀ j, ‖f j‖ ≤ ‖X‖) ∧ (∀ j, ‖g j‖ ≤ 1) ∧
        (c.tensor d).pull X = pack f g := by
  let e := (Fintype.equivFin ((B × D) × (B × D))).symm
  let E j := single (e j).1.1 (e j).2.1 (1 : ℝ)
  let F j := single (e j).1.2 (e j).2.2 (1 : ℝ)
  let r j := X (e j).1 (e j).2
  refine ⟨fun j => r j • c.pull (E j), fun j => d.pull (F j), ?_, ?_, ?_⟩
  · intro j
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((c.pull_norm_le _).trans (single_norm _ _))).trans (entry_norm X _ _)
  · exact fun j => (d.pull_norm_le _).trans (single_norm _ _)
  · have h : (∑ j, r j • (E j ⊗ₖ F j)) = X := by
      simp only [r, E, F, single_kronecker_single, mul_one, smul_single, smul_eq_mul]
      rw [e.sum_comp (fun p => single p.1 p.2 (X p.1 p.2)), Fintype.sum_prod_type]
      exact (matrix_eq_sum_single X).symm
    rw [← h, pull_sum, pack]
    simp only [pull_smul, pull_tensor, smul_kronecker]

theorem lift_of_close {ι : Type*} {A₁ A₂ B₁ B₂ : ι → Type}
    [∀ i, Fintype (A₁ i)] [∀ i, Fintype (A₂ i)] [∀ i, Fintype (B₁ i)] [∀ i, Fintype (B₂ i)]
    [∀ i, DecidableEq (A₁ i)] [∀ i, DecidableEq (A₂ i)]
    [∀ i, DecidableEq (B₁ i)] [∀ i, DecidableEq (B₂ i)]
    {l : Filter ι} {ρ : ∀ i, Matrix (A₁ i × A₂ i) (A₁ i × A₂ i) ℝ}
    {σ : ∀ i, Matrix (B₁ i × B₂ i) (B₁ i × B₂ i) ℝ}
    (hρ : ∀ i, (ρ i).PosSemidef) (htr : ∀ i, (ρ i).trace = 1)
    (hσ : ∀ i, (σ i).PosSemidef) (hts : ∀ i, (σ i).trace = 1)
    (h : ∀ δ : ℝ, 0 < δ → ∃ a b : ℕ, ∀ᶠ i in l,
      ∃ (ea : Channel (B₁ i) (Fin a)) (eb : Channel (B₂ i) (Fin b))
        (da : Channel (Fin a) (A₁ i)) (db : Channel (Fin b) (A₂ i)),
        Close δ (ρ i) ((da.tensor db).map ((ea.tensor eb).map (σ i)))) :
    Lift l ρ σ := by
  intro t ht K hK ε hε
  let W := 2 * K + (t + 2) * K ^ 2
  have hW : 0 < W := by dsimp [W]; positivity
  let δ := ε / W
  have hδ : 0 < δ := div_pos hε hW
  obtain ⟨a,b,he⟩ := h δ hδ
  refine ⟨Fintype.card ((Fin a × Fin b) × (Fin a × Fin b)), max K 1,
    zero_le_one.trans (le_max_right _ _), ?_⟩
  filter_upwards [he] with i hi X hX
  obtain ⟨ea,eb,da,db,hclose⟩ := hi
  let τ := (ea.tensor eb).map (σ i)
  let υ := (da.tensor db).map τ
  let Y := (da.tensor db).pull X
  have hτ : τ.PosSemidef := (ea.tensor eb).map_positive (hσ i)
  have hυ : υ.PosSemidef := (da.tensor db).map_positive hτ
  have htu : υ.trace = 1 := by rw [show υ.trace = τ.trace from (da.tensor db).trace_map τ,
    show τ.trace = (σ i).trace from (ea.tensor eb).trace_map (σ i), hts i]
  have hp := hclose.product hδ.le (hρ i) hυ (htr i) htu
  have hb := hclose.objective_le hp hδ.le ht.le hX
  change objective (ρ i) (UniqueCFT.Entropy.Mutual.product (ρ i)) t X ≤
    objective υ (UniqueCFT.Entropy.Mutual.product υ) t X + δ * W at hb
  rw [show δ * W = ε from div_mul_cancel₀ ε hW.ne'] at hb
  obtain ⟨f,g,hf,hg,hfg⟩ := pull_as_pack ea eb Y
  refine ⟨f,g,fun j => (hf j).trans (((da.tensor db).pull_norm_le X).trans
    (hX.trans (le_max_left _ _))),fun j => (hg j).trans (le_max_right _ _), ?_⟩
  exact hb.trans ((add_le_add ((da.objective_tensor_pull db hτ ht.le X).trans
    (ea.objective_tensor_pull eb (hσ i) ht.le Y)) le_rfl).trans_eq (by rw [hfg]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
