module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Rows

/-! Stopping one step earlier in the scalar estimate for the exposed fourth cumulants. -/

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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : Walk μ K}
  {S : Low.Stop T} {Q : V → Ω → ℝ} {v : Fin K → Record K → Ω → ℝ}
  {γ : Fin K → Record K → ℝ} {ξ : Record K}

variable {Λ : Scale V} {J : ℕ} {τ : ℝ} {B : One.Column S V}

omit [Fintype V] [DecidableEq V] in
theorem price_sq (hτ : 0 ≤ τ) (v : ℝ) :
    ((3:ℕ).factorial * (v^3)^2) * (16 * Real.exp 1 * τ * v^2) ≤ (20 * √τ * v^4)^2 := by
  rw [mul_pow,mul_pow,Real.sq_sqrt hτ]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 3))
        (by norm_num : (0:ℝ) ≤ 16)) hτ) (sq_nonneg v)) (by positivity)) ?_
  norm_num [Nat.factorial]
  nlinarith [mul_nonneg hτ (show 0 ≤ v^8 by positivity)]

/-- The sum of the frozen rows at any cutoff is exactly the norm of the stopped path. -/
theorem frozen_sq (B : One.Column S V) (m J : ℕ) (Λ : Scale V) (I : Option (Set V))
    (t : ℕ) (ξ : Record K) :
    ∑ a : Cell J K V, frozenRow B.site m Λ.A Λ.L Λ.T Λ.height Λ.v I
        (fun k r x => B.read (min t k) ξ ⟨r,x⟩) a ^ 2 =
      ‖B.path (One.weight B.site m J Λ I) t ξ‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun a _ => ?_
  simp only [One.Column.path,Report.vector,One.weight,labelWeight,Report.final,Report.table,
    frozenRow,Real.norm_eq_abs,sq_abs]
  split_ifs <;> simp

theorem exposure (hF : B.F = fun _ => 1) (h : Ahead B.site m Λ) (hL : 3 < Λ.L) (hJ : 4 ≤ J)
    (hm : ∀ x, count B.site x K ≤ m) (hJ' : J ≤ 2*m) (hτ : 0 ≤ τ)
    (hg : ∀ k, B.γ k ξ ^2 ≤ τ/m) (I : Option (Set V)) {Z : ℝ} (hZ : 0 ≤ Z)
    (hz : ∀ k < S.time ξ, ‖B.path (One.weight B.site m J Λ (trim I)) k ξ‖ ≤ Z) :
    norm 2 (Lift.sheet B.site m I (thermal S B.Q B.site B.γ ξ)) ≤ 20 * √τ * Λ.v^4 * Z := by
  let t := S.time ξ - 1
  let g (k : Fin K) := Low.upTo (S.time ξ) k (B.γ k ξ)
  let φ (k r : ℕ) (x : Fin r → V) := B.read (min t k) ξ ⟨r,x⟩
  have h₁ : thermal S B.Q B.site B.γ ξ =
      fun k (x : Fin 3 → V) => g k * φ k 4 (Fin.cons (B.site k) x) := by
    funext k x
    by_cases hk : k.val < S.time ξ
    · have ht : k.val ≤ t := by unfold t; omega
      simp only [thermal,g,φ,One.Column.read,min_eq_right ht,min_eq_left hk.le,hF,
        single_four B.hQ (S.mass_ne hk.le)]
    · simp [thermal,g,Low.upTo_of_ge hk]
  have h₂ (k : Fin K) : g k ^ 2 ≤ τ/m := by
    by_cases hk : k.val < S.time ξ
    · simpa only [g,Low.upTo_of_lt hk] using hg k
    · rw [show g k = 0 from Low.upTo_of_ge hk _,zero_pow two_ne_zero]
      positivity
  have hv := Λ.v_pos
  by_cases ht : 0 < S.time ξ
  swap
  · have h₀ : Lift.sheet B.site m I (thermal S B.Q B.site B.γ ξ) = 0 := by
      ext k z
      have hk : ¬ k.val < S.time ξ := by omega
      simp [Lift.sheet,Lift.tagged,Lift.kernel,thermal,Low.upTo_of_ge hk]
    rw [h₀,Schatten.norm_zero (by norm_num)]
    positivity
  rw [h₁]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  refine (sheet_le h hL hJ hm hJ' hτ I (φ := φ)
    (fun k r π x => B.read_perm _ _ r π x) h₂).trans ?_
  rw [← mul_assoc,show φ = _ from rfl,frozen_sq,mul_pow]
  exact mul_le_mul (price_sq hτ _) (pow_le_pow_left₀ (norm_nonneg _)
    (hz t (by unfold t; omega)) 2) (sq_nonneg _) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
