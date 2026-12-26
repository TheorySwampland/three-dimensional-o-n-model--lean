module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Correction

/-! Summing the extra-signal terms in the square norm of the full stopped observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V]
  {Λ : Scale V} {u : ℝ}

namespace Column

variable (B : Column S V)

def Budget (E : ℝ) : Prop :=
  ∀ ξ, ∑ k : Fin K with k.val < S.time ξ,
    T.mean k.val ξ (fun ω => B.v k ξ ω ^ 2) ≤ E ^ 2

variable {B}

theorem of_energy {E : ℝ} (he : 0 ≤ E) (h : B.Budget E) {I : Option (Set V)} {F : Stream K V}
    {ξ : Record K} {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ k : Fin K, k.val < S.time ξ →
      norm 4 (Lift.cellRows B.site m J Λ I k (F ξ k)) ≤ c * B.energy ξ k)
    (hd : ∀ k : Fin K, ¬k.val < S.time ξ → F ξ k = 0) :
    norm 4 (Lift.pulse B.site m J Λ I (F ξ)) ≤ c * E := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc he) ?_
  rw [pulse_sq,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h ξ) (sq_nonneg _))
  rw [sum_filter,mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k.val < S.time ξ
  · rw [ite_eq_left hk,← B.energy_sq,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _ _) (hl k hk) _
  · have h₁ : Lift.cellRows B.site m J Λ I k (F ξ k) = 0 := by
      ext x i
      simp [Lift.cellRows,hd k hk]
    rw [h₁,Schatten.norm_zero (by norm_num),ite_eq_right hk,mul_zero,zero_pow two_ne_zero]

omit [DecidableEq V] [Fintype V] in
theorem dead_extra (B : Column S V) (ξ : Record K) (k : Fin K) (h : ¬k.val < S.time ξ) :
    B.extra ξ k = 0 := by funext a c; rw [extra,Low.upTo_of_ge h]; rfl

omit [DecidableEq V] [Fintype V] in
theorem dead_correction (B : Column S V) (d : ℕ) (ξ : Record K) (k : Fin K)
    (h : ¬k.val < S.time ξ) :
    B.correction d ξ k = 0 := by funext a c; rw [correction,Low.upTo_of_ge h]; rfl

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
