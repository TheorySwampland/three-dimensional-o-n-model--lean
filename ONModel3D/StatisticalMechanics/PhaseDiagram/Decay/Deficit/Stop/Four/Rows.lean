module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Rise

/-! The square-function estimate for the third response to the raw signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (lowMass shifted Mark Layout)

variable {V : Type} [Fintype V] [DecidableEq V] {K m d : ℕ}
  {site : Fin K → V} {I : Option (Set V)}

variable {Λ : Scale V} {J : ℕ} {τ : ℝ}

theorem rows_le (h : Ahead site m Λ) (hL : 3 < Λ.L) (hJ : 4 ≤ J)
    (I : Option (Set V)) (φ : ℕ → (r : ℕ) → (Fin r → V) → ℝ) (g : Fin K → ℝ)
    (k : Fin K) :
    lowMass site m k I (fun x : Fin 3 → V => g k * φ k 4 (Fin.cons (site k) x)) ≤
      ((3:ℕ).factorial * (Λ.v^3)^2) * ∑ a : Cell J K V,
        riseRow site m Λ.A Λ.L Λ.T Λ.height Λ.v (fun k => g k ^ 2) (trim I) φ k a ^ 2 := by
  let i : Fin (J+1) := ⟨3,by omega⟩
  have hv := Λ.v_pos
  have hd : 0 < ((3:ℕ).factorial:ℝ) * (Λ.v^3)^2 := by positivity
  rw [← div_le_iff₀' hd,lowMass,sum_div,Fintype.sum_sigma]
  refine le_trans ?_ (single_le_sum (f := fun r : Fin (J+1) => ∑ p,
    riseRow site m Λ.A Λ.L Λ.T Λ.height Λ.v (fun k => g k ^ 2) (trim I) φ k
      (⟨r,p⟩ : Cell J K V) ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => le_of_eq ?_
  simp only [i,row_eq φ g h hL hJ I k,← sum_mul]
  rw [Joint.present_sq hL (by omega : 3 ≤ J)]
  ring

theorem sheet_le (h : Ahead site m Λ) (hL : 3 < Λ.L) (hJ : 4 ≤ J)
    (hm : ∀ x, count site x K ≤ m) (hJ' : J ≤ 2*m) (hτ : 0 ≤ τ)
    (I : Option (Set V)) {φ : ℕ → (r : ℕ) → (Fin r → V) → ℝ} {g : Fin K → ℝ}
    (hφ : ∀ k r (π : Equiv.Perm (Fin r)) y, φ k r (y ∘ π) = φ k r y)
    (hg : ∀ k, g k ^ 2 ≤ τ/m) :
    norm 2 (Lift.sheet site m I (fun k (x : Fin 3 → V) => g k * φ k 4 (Fin.cons (site k) x)))^2 ≤
      ((3:ℕ).factorial * (Λ.v^3)^2) * (16 * Real.exp 1 * τ * Λ.v^2 *
        ∑ a : Cell J K V, frozenRow site m Λ.A Λ.L Λ.T Λ.height Λ.v (trim I) φ a ^ 2) := by
  rw [sheet_sq]
  refine (sum_le_sum fun k _ => rows_le h hL hJ I φ g k).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (riseRow_le Λ.one_le Λ.height Λ.v_pos hm hJ' hτ
    (s := fun k => g k ^ 2) (fun k => ⟨sq_nonneg _,hg k⟩) _ hφ) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
