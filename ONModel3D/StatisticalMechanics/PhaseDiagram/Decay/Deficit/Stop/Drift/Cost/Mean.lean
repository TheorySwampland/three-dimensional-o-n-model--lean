module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Insert

/-! The degree-zero insertion is the conditional mean of the shift. Its stacked
cost follows by summing the Gram matrices over the observation times. -/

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

theorem norm_pile_weight {O X Y : Type} [Fintype O] [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : O → ℝ) (Y₀ : O → Matrix X Y ℝ) (hf : ∑ j, f j ^ 2 ≤ E^2) (hE : 0 ≤ E)
    (hY : ∀ j, norm 4 (Y₀ j) ≤ c) (hc : 0 ≤ c) :
    norm 4 (Lift.pile fun j => f j • Y₀ j) ≤ E * c := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hE hc) ?_
  have h := norm_sq_le_of_gram (Lift.pile fun j => f j • Y₀ j)
    (fun j => f j • Y₀ j) (by
      ext x y
      simp only [Matrix.mul_apply,Matrix.sum_apply,Lift.pile,of_apply,transpose_apply,Fintype.sum_prod_type])
  refine h.trans ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [Schatten.norm_smul (by norm_num),mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _ _) (hY j) _) (sq_nonneg _)

theorem Inputs.mean_stack (h : Inputs P J ℓ v g C E) :
    Stacked S site m J Λ p δ B (price Λ * a * (C*C))
      (fun j ξ x y => T.mean j.val ξ (v j ξ) * T.pairTable Q j.val ξ x y) := by
  obtain ⟨b,hb⟩ := h.majorants.base P.tame
  intro I I'
  have h₁ := (hb.dual h.positive h.common I I').scale h.positive h.energy
  refine Two.mono (h₁.le h.positive.le (fun _ => norm_nonneg _ _) ?_) h.provisional_nonneg
    (mul_le_mul_of_nonneg_right (h.energy_le.trans
      (le_mul_of_one_le_left h.nonneg h.layout.rank.one_le_price)) (mul_self_nonneg _))
  intro ξ
  let f (j : Fin K) := if j.val < S.time ξ then T.mean j.val ξ (v j ξ) else 0
  have h₂ : ∑ j, f j ^ 2 ≤ E^2 := by
    refine le_trans ?_ (h.paid ξ)
    rw [sum_filter]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j.val < S.time ξ
    · have h₃ := pow_le_pow_left₀ (abs_nonneg _)
        (mean_abs_le_root (h.tame j ξ) (S.good ξ j hj).1) 2
      rw [sq_abs,Real.sq_sqrt (T.mean_nonneg fun _ => sq_nonneg _)] at h₃
      simpa only [f,hj,ite_true] using h₃
    · simp [f,hj]
  have h₃ := hb.cover I I' ξ
  refine le_trans (le_of_eq (congrArg (norm 4) ?_))
    (norm_pile_weight f _ h₂ h.energy h₃.norm_le h₃.nonneg)
  ext ⟨j,x⟩ y
  by_cases hj : j.val < S.time ξ
  · simp only [f,hj,ite_true,noiseMatrix,of_apply,Lift.pile,current,Lift.block,raise_smul]
  · simp [f,hj,noiseMatrix,Lift.pile,current,Lift.block,raise]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
