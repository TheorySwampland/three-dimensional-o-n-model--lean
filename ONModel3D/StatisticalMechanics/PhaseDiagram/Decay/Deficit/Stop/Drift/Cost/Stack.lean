module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Input

/-! Costs of stopped stacks, stable under sums and multiplication by bounded
predictable or pathwise coefficients. See positive/insert.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open Ladder.Pair (Form value Natural)
open Ladder.Lift (price block sheet)
open LowSplit (power rate fractionPower)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R d n n' : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {p δ B C A E a b c c' D D' : ℝ}
  {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}
  {I I' : Mark R} {P : LowSplit S Q site m Λ p δ B a}

/-- A two-mark bound for each orientation and both exponents of a stopped stack. -/
def Stacked (S : Low.Stop T) (site : Fin K → ↥(slab s w R)) (m J : ℕ)
    (Λ : Scale ↥(slab s w R)) (p δ B c : ℝ) (F : PairStream ↥(slab s w R) K) : Prop :=
  ∀ I I' : Mark R, Two S.chance.tree p δ B c I I' (stackFee S site m J Λ I I' F)

/-- The matrix of live rows in the stack. -/
def stacked (S : Low.Stop T) (site : Fin K → ↥(slab s w R)) (m J : ℕ)
    (Λ : Scale ↥(slab s w R)) (I I' : Mark R) (F : PairStream ↥(slab s w R) K) (ξ : Record K) :=
  noiseMatrix (J := J) site m Λ.A Λ.L Λ.T Λ.height Λ.v (I.label s w) (I'.label s w)
    (fun j => if j.val < S.time ξ then F j ξ else 0)

theorem norm_row_scale {Y X : Type} [Fintype Y] [Fintype X] [DecidableEq X]
    {s : Y → ℝ} {α : ℝ} (ha : 0 ≤ α) (hs : ∀ y, |s y| ≤ α) (N : Matrix Y X ℝ) :
    norm 4 (Matrix.of fun y x => s y * N y x) ≤ α * norm 4 N := by
  refine (norm_le_of_values (by norm_num) (sq_nonneg α) (M := N) ?_).trans_eq
    (by rw [Real.sqrt_sq ha])
  intro z
  have h₁ (y) : ((Matrix.of fun y x => s y * N y x) *ᵥ z) y = s y * (N *ᵥ z) y := by
    simp [mulVec,dotProduct,mul_sum,mul_assoc]
  rw [dotProduct,dotProduct,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [h₁,← sq,mul_pow,← sq,← sq_abs (s y)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hs y) _) (sq_nonneg _)

namespace Stacked

variable {F G : PairStream ↥(slab s w R) K} (h : Stacked S site m J Λ p δ B c F)

include h

theorem mono (hB : 0 ≤ B) (hc : c ≤ c') : Stacked S site m J Λ p δ B c' F :=
  fun I I' => (h I I').mono hB hc

theorem congr (he : ∀ j : Fin K, ∀ ξ, j.val < S.time ξ → ∀ x y, F j ξ x y = G j ξ x y) :
    Stacked S site m J Λ p δ B c G := by
  intro I I'
  have h₁ : stackFee S site m J Λ I I' F = stackFee S site m J Λ I I' G := by
    funext ξ
    unfold stackFee
    congr 2
    funext j
    split_ifs with hj
    · exact funext fun x => funext (he j ξ hj x)
    · rfl
  rw [← h₁]
  exact h I I'

theorem add (hp : 2 ≤ p) (h' : Stacked S site m J Λ p δ B c' G) :
    Stacked S site m J Λ p δ B (c+c') (fun j ξ x y => F j ξ x y + G j ξ x y) := by
  intro I I'
  refine ((h I I').add hp (h' I I')).le (by linarith) (fun _ => norm_nonneg _ _) fun ξ => ?_
  refine le_trans (le_of_eq (congrArg (norm 4) ?_))
    (norm_add_le (by norm_num) (stacked S site m J Λ I I' F ξ) (stacked S site m J Λ I I' G ξ))
  ext ⟨j,x⟩ y
  by_cases hj : j.val < S.time ξ
  · simp only [stacked,noiseMatrix,of_apply,hj,ite_true,raise_add,Matrix.add_apply]
  · simp [stacked,noiseMatrix,hj,raise]

theorem scale {t : Fin K → Record K → ℝ} (hp : 0 < p) (hc : 0 ≤ c')
    (ht : ∀ j : Fin K, ∀ ξ, j.val < S.time ξ → |t j ξ| ≤ c') :
    Stacked S site m J Λ p δ B (c'*c) (fun j ξ x y => t j ξ * F j ξ x y) := by
  intro I I'
  refine ((h I I').scale hp hc).le hp.le (fun _ => norm_nonneg _ _) fun ξ => ?_
  let u (p : Fin K × Cell J K ↥(slab s w R)) := if p.1.val < S.time ξ then t p.1 ξ else 0
  have hu (p) : |u p| ≤ c' := by
    unfold u
    split_ifs with h'
    · exact ht _ _ h'
    · rwa [abs_zero]
  refine le_trans (le_of_eq (congrArg (norm 4) ?_))
    (norm_row_scale hc hu (stacked S site m J Λ I I' F ξ))
  ext ⟨j,x⟩ y
  by_cases hj : j.val < S.time ξ
  · simp only [u,stacked,noiseMatrix,of_apply,hj,ite_true,raise_smul,Matrix.smul_apply,smul_eq_mul]
  · simp [u,stacked,noiseMatrix,hj,raise]

end Stacked

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
