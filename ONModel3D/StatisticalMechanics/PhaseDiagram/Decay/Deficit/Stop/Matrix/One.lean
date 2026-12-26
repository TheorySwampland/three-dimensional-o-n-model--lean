module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Many

/-! Extract one report from a full stack, or add it back after the preceding prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Ladder Endpoint Finset Matrix


open Report (Record)
open Schatten (norm raise rows)

variable {n : Type} [Fintype n] [DecidableEq n] {K : ℕ}

def rowAt (k : Fin K) (N : Matrix (Fin K × n) n ℝ) : Matrix n n ℝ :=
  Matrix.of fun a b => N (k,a) b

theorem norm_rowAt (k : Fin K) (N : Matrix (Fin K × n) n ℝ) :
    norm 4 (rows (fun p => p.1 = k) N) = norm 4 (rowAt k N) := by
  let M := rows (fun p : Fin K × n => p.1 = k) N
  have he : Mᵀ * M = (rowAt k N)ᵀ * rowAt k N := by
    ext a b
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,
      sum_eq_single_of_mem k (mem_univ _)]
    · simp [M,rows,rowAt]
    · intro i _ hi
      simp [M,rows,hi]
  exact (pow_left_inj₀ (Schatten.norm_nonneg _ _) (Schatten.norm_nonneg _ _) two_ne_zero).mp
    (by rw [Schatten.norm_four_sq,Schatten.norm_four_sq,← he])

theorem rowAt_le (k : Fin K) (N : Matrix (Fin K × n) n ℝ) :
    norm 4 (rowAt k N) ≤ norm 4 N :=
  (norm_rowAt k N).symm.trans_le (Schatten.norm_rows_le _ _)


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {J R : ℕ}

namespace Board

variable (P : Board μ s w R K J)

def noise (I I' : Mark R) (k : ℕ) (ξ : Record K) :=
  noiseMatrix (J := J) P.site P.m P.Λ.A P.Λ.L P.Λ.T P.Λ.height P.Λ.v
    (I.label s w) (I'.label s w) (fun j => if j.val < k then P.T.heat P.Q j ξ else 0)

def block (I I' : Mark R) (k : Fin K) (ξ : Record K) :=
  raise Report.final (P.coeff I) (P.coeff I') Report.table k (P.T.heat P.Q k ξ)

theorem noise_row (I I' : Mark R) (j : Fin K) (k : ℕ) (ξ : Record K) (hj : j.val < k) :
    rowAt j (P.noise I I' k ξ) = P.block I I' j ξ := by
  ext a b
  simp only [rowAt,noise,noiseMatrix,of_apply,ite_eq_left hj]
  rfl

theorem block_le (I I' : Mark R) (j : Fin K) (k : ℕ) (ξ : Record K) (hj : j.val < k) :
    norm 4 (P.block I I' j ξ) ≤ P.stack I I' k ξ :=
  (congrArg (norm 4) (P.noise_row I I' j k ξ hj).symm).trans_le (rowAt_le _ _)

theorem stack_add (I I' : Mark R) (j : Fin K) (ξ : Record K) :
    P.stack I I' (j.val+1) ξ ≤ P.stack I I' j.val ξ + norm 4 (P.block I I' j ξ) := by
  have h : P.noise I I' (j.val+1) ξ = P.noise I I' j.val ξ +
      rows (fun p => p.1 = j) (P.noise I I' (j.val+1) ξ) := by
    ext ⟨k,a⟩ b
    rcases lt_trichotomy k j with h | rfl | h
    · simp [noise,noiseMatrix,rows,h,h.le,ne_of_lt h]
    · simp [noise,noiseMatrix,rows,raise]
    · simp [noise,noiseMatrix,rows,not_lt.mpr h.le,not_le.mpr h,ne_of_gt h]
  change norm 4 (P.noise I I' _ ξ) ≤ _
  rw [h]
  refine (Schatten.norm_add_le (by norm_num) _ _).trans ?_
  rw [norm_rowAt,P.noise_row _ _ _ _ _ (Nat.lt_succ_self _)]
  exact le_rfl

theorem stack_zero (I I' : Mark R) (ξ : Record K) : P.stack I I' 0 ξ = 0 := by
  have h : P.noise I I' 0 ξ = 0 := by
    ext ⟨k,a⟩ b
    simp [noise,noiseMatrix,raise]
  change norm 4 (P.noise I I' 0 ξ) = _
  rw [h,Schatten.norm_zero (by norm_num)]

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
