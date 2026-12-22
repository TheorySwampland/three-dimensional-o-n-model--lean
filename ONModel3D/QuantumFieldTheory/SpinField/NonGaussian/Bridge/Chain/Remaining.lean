module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Visit

/-! Read the complementary final radius under the path law with arbitrary initial radii. A subsequent mark measures the decrement since this entrance, including a possible terminal stay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

theorem remaining (hq : 0 ≤ q) (a b x : I) :
    (∫⁻ t, ENNReal.ofReal (t 0 x * vacuum g (t 0)) ∂Walk.paths g a b (initial q)) =
    ENNReal.ofReal (q x * source g q a b - pairSource g q a b x / 2) := by
  let f (r : I → ℝ) := r x * vacuum g r
  have hc : Continuous f := (continuous_apply _).mul (continuous_vacuum g)
  rw [Walk.paths_stop g a b (initial q) hc]
  refine Walk.integral_eq g (Q := q) (Walk.stop_continuous b hc)
    (F := fun i r => r x * source g r i b - pairSource g r i b x / 2)
    (fun i => ((continuous_apply x).mul (continuous_source g i b)).sub
      ((continuous_pairSource g i b x).div_const _)) ?_
    (fun i r hr _ => remainingSource_nonneg g hr i b x) ?_ a (initial q) hq le_rfl
  · intro i r hr _
    unfold Walk.stop
    split
    · exact mul_nonneg (hr x) (vacuum_pos _ _).le
    exact le_rfl
  intro i r hr _
  rw [remainingSource_step g r hr i b x]
  by_cases he : i = b <;> simp [Walk.stop,f,he]

theorem remaining_law (hq : 0 ≤ q) (a b x : I) :
    (∫ t, t 0 x ∂Marked.law g q a b) =
      q x * response g q a b - pairResponse g q a b x / 2 := by
  have hi := integrable_end g hq a b (continuous_apply x)
  have hn : ∀ᵐ t ∂Marked.law g q a b, 0 ≤ t 0 x :=
    (Marked.law_bound g a b hq).mono fun _ h => h.1 x
  have hm : Measurable fun t : History I => ENNReal.ofReal (t 0 x) :=
    ((measurable_pi_apply x).comp (measurable_pi_apply 0)).ennreal_ofReal
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable,Marked.law_eval g q a b hm]
  have he (t : History I) : ENNReal.ofReal (vacuum g (t 0)) * ENNReal.ofReal (t 0 x) =
      ENNReal.ofReal (t 0 x * vacuum g (t 0)) := by
    rw [← ENNReal.ofReal_mul (vacuum_pos _ _).le,mul_comm]
  simp_rw [he]
  rw [remaining g hq,ENNReal.toReal_div,ENNReal.toReal_ofReal (remainingSource_nonneg g hq a b x),
    ENNReal.toReal_ofReal (vacuum_pos _ _).le,response_eq,pairResponse]
  ring

theorem time_law (hq : 0 ≤ q) (a b x : I) :
    (∫ t, q x - t 0 x ∂Marked.law g q a b) = pairResponse g q a b x / 2 := by
  have := Marked.law_finite g a b hq
  rw [integral_sub (integrable_const _) (integrable_end g hq a b (continuous_apply x)),
    integral_const,Marked.law_real g a b hq,smul_eq_mul,remaining_law g hq]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
