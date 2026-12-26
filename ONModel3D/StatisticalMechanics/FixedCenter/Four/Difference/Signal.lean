module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Definition
import Mathlib.Tactic.Ring

/-! Identification of the two centered tests with the Cartesian
scores from the drift formula. The identities extend to zero radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open MeasureTheory Four.Stream PhaseDiagram
open Leaf (Side)
open Four.Normal (parts)
open scoped ComplexConjugate

private theorem polar (z : ℂ) : (‖z‖ : ℂ) * (parts z).2 = z := Normal.polar_parts z

private theorem unit_mul (z : ℂ) : (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · exact mul_div_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr hz))

private theorem first_identity (a d z : ℂ) :
    ‖a‖ * ‖d‖ * ‖z‖ * XY.re ((parts a).2 / ((parts d).2 * (parts z).2)) =
      (conj (z / (‖z‖ : ℂ)) * (a * conj d)).re * ‖z‖ := by
  have he : ((‖a‖ * ‖d‖ * ‖z‖ : ℝ) : ℂ) *
      (((parts a).2 / ((parts d).2 * (parts z).2) : Circle) : ℂ) =
      (‖z‖ : ℂ) * (conj (z / (‖z‖ : ℂ)) * (a * conj d)) := by
    calc
      _ = conj ((‖z‖ : ℂ) * (parts z).2) *
          ((‖a‖ : ℂ) * (parts a).2 * conj ((‖d‖ : ℂ) * (parts d).2)) := by
        simp only [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
          Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
        ring
      _ = conj ((‖z‖ : ℂ) * (z / (‖z‖ : ℂ))) * (a * conj d) := by
        rw [polar, polar, polar, unit_mul]
      _ = _ := by rw [map_mul, Complex.conj_ofReal, mul_assoc]
  rw [XY.re, ← Complex.re_ofReal_mul, he, Complex.re_ofReal_mul, mul_comm]

private theorem second_identity (s : ℝ) (z : ℂ) :
    ‖z‖ / s * XY.re (parts z).2 = ‖z‖ * (z / (‖z‖ : ℂ)).re / s := by
  rw [XY.re, div_mul_eq_mul_div, ← Complex.re_ofReal_mul, polar, ← Complex.re_ofReal_mul, unit_mul]

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph N V E)

theorem signal_true (s : ℝ) (ω : Snapshot N V E) (i : Side E) :
    signal G s true ω i = Flow.terminalScore G ω.1 s ω.2 i -
      Leaf.K G.u G.v (G.amp ω.1 true) 0 s (G.T ω.1 s ω.2 true) i := by
  rw [signal, Shift.signal, amp_record]
  refine congrArg (· - _) ?_
  let a := G.A ω.1.1 (Leaf.corner G.u G.v i) true
  let d := ω.1.2 (i.1,true)
  let z := G.Z ω.1 s ω.2 (i,true)
  change ‖a * conj d‖ * ‖z‖ * XY.re ((parts a).2 / ((parts d).2 * (parts z).2)) = _
  rw [norm_mul, Complex.norm_conj]
  exact first_identity a d z

theorem signal_false (s : ℝ) (ω : Snapshot N V E) (i : Side E) :
    signal G s false ω i = Flow.centralScore G ω.1 s ω.2 i -
      Leaf.C G.u G.v (G.amp ω.1 true) 0 s (G.T ω.1 s ω.2 true) i := by
  rw [signal, Shift.signal, amp_record]
  refine congrArg (· - _) ?_
  let d := ω.1.2 (i.1,true)
  let z := G.Z ω.1 s ω.2 (i,true)
  change ‖z‖ / s * XY.re ((parts d).2 * (parts z).2 / (parts d).2) = _
  rw [mul_div_cancel_left]
  exact second_identity s z

theorem deviation_eq (a : E → ℝ) (s : ℝ) (ω : Snapshot N V E) (i : Side E) :
    Flow.deviation G a ω.1 s ω.2 i =
      (signal G s true ω i * U G a s ω i - signal G s false ω i * W G a s ω i) /
        G.T ω.1 s ω.2 true i ^ 2 := by
  rw [signal_true, signal_false]
  rfl

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem central_eq (s : ℝ) (ω : Snapshot N V E) (i : Side E) :
    Flow.centralScore G ω.1 s ω.2 i = (G.Z ω.1 s ω.2 (i,true)).re / s := by
  rw [Flow.centralScore, Flow.unit, Graph.T, ← Complex.re_ofReal_mul, unit_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end
