module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Stack

/-! The scalar square functions and the two observation columns used as inputs of the
low insertions. -/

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

variable (B : Column S V) (I : Option (Set V))

/-- A centered scalar observation with the stopped indicator. -/
def observed : Stream K V := fun ξ k x _ => B.shock k ξ x

/-- Noise without the derivative, with the denominator. -/
def low : Stream K V := fun ξ k x _ => B.residual k ξ x

/-- The numerator of that noise. -/
def lower : Stream K V := B.extra + (-B.correction 1) + (-B.correction 2) + (-B.cubic)

/-- The numerator of the noise before the cubic correction is added back. -/
def rawGlow : Stream K V := fun ξ k a _ =>
  Low.upTo (S.time ξ) k (Pair.value (T.glowForm B.Q B.F k ξ) a (Walk.blank V))

omit [Fintype V] [DecidableEq V] in
theorem raised_eq : B.raised = B.rawGlow + B.cubic := by
  funext ξ k a c
  simp only [raised,rawGlow,cubic,T.raisedGlow_eq,Low.upTo,Pi.add_apply]
  split_ifs <;> simp

variable {B}

theorem norm_pulse (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (I : Option (Set V))
    (F : Fin K → Record K → Entry V → ℝ) (ξ : Record K) :
    norm 4 (Lift.pulse site m J Λ I (fun k x (_ : Unit) => F k ξ x)) ^ 2 =
      ∑ k, ‖Report.shift Report.final (weight site m J Λ I) Report.table F k ξ‖ ^ 2 := by
  rw [pulse_sq]
  refine sum_congr rfl fun k _ => ?_
  rw [unit_sq,Report.norm_shift]
  refine sum_congr rfl fun x _ => ?_
  simp only [Lift.cellRows,Matrix.of_apply,weight]
  split_ifs <;> simp

theorem low_sq (B : Column S V) (ξ : Record K) :
    norm 4 (Lift.pulse B.site m J Λ I (B.low ξ)) ^ 2 = B.lowPart (weight B.site m J Λ I) ξ :=
  norm_pulse B.site m J Λ I B.residual ξ

theorem observed_norm (B : Column S V) (ξ : Record K) :
    norm 4 (Lift.pulse B.site m J Λ I (B.observed ξ)) = B.pulse (weight B.site m J Λ I) ξ := by
  rw [pulse,Report.variation,noise,← norm_pulse]
  exact (Real.sqrt_sq (norm_nonneg _ _)).symm

omit [Fintype V] [DecidableEq V] in
theorem low_le (B : Column S V) (ξ : Record K) (k : Fin K) (x : Entry V) :
    |B.low ξ k x ()| ≤ 2 * |B.lower ξ k x ()| := by
  by_cases h : k.val < S.time ξ
  · have h₁ := pow_le_pow_left₀ (abs_nonneg _) (S.small ξ k h) 2
    rw [sq_abs] at h₁
    have h₂ : 1/2 ≤ 1 - T.drift k ξ ^ 2 := by linarith
    have h₃ : B.low ξ k x () = B.lower ξ k x () / (1-T.drift k ξ ^ 2) := by
      simp only [low,residual,Low.upTo_of_lt h,Walk.lowGlow,Walk.lowRead,lower,Pi.add_apply,
        Pi.neg_apply,extra,correction,cubic]
      ring
    rw [h₃,abs_div,abs_of_pos (by linarith : 0 < 1 - T.drift k ξ ^ 2)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h₂).trans_eq (by ring)
  · rw [low,residual,Low.upTo_of_ge h,abs_zero]
    positivity

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
