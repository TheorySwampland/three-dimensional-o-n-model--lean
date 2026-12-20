module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Boundary

/-! Comparison with a finite Gibbs window, continuity/quenched.md, lines
29–33. Besides the boundary term, only the sites missed by the embedded
window can change the score of the periodic extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory Pressure
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] (P : Perturbation N)
  {s x B β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

def windowScore (U : Finset Site) (s x : ℝ) (ω : Site → Option (Fin 3))
    (σ : SpinConfiguration N) : ℝ :=
  ∑ a ∈ U, (s * P.linear x (σ a) + P.mark (ω a) (σ a))

theorem continuous_windowScore (U : Finset Site) (s x : ℝ) (ω : Site → Option (Fin 3)) :
    Continuous (P.windowScore U s x ω) :=
  continuous_finsetSum _ fun a _ =>
    (((P.continuous_linear x).comp (continuous_apply a)).const_mul s).add
      ((P.continuous_mark (ω a)).comp (continuous_apply a))

theorem dependsOn_windowScore (U : Finset Site) (s x : ℝ) (ω : Site → Option (Fin 3)) :
    DependsOn (P.windowScore U s x ω) (U : Set Site) := by
  intro σ τ h
  exact Finset.sum_congr rfl fun a ha => by rw [h a ha]

theorem abs_score_sub_windowScore_le (U : Finset Site) (π : Site →+ T)
    (hp : Set.InjOn π (U : Set Site)) (hs : 0 ≤ s) (hs' : s ≤ 1) (hB : 0 ≤ B)
    (hlin : ∀ v, |P.linear x v| ≤ B) (hmark : ∀ j v, |P.mark j v| ≤ B)
    (ω : T → Option (Fin 3)) (η : PeriodicConfig N T) :
    |P.score s x ω η - P.windowScore U s x (ω ∘ π) (extendPeriod π η)| ≤
      2 * B * ((Fintype.card T : ℝ) - U.card) := by
  let f (a : T) := s * P.linear x (η a) + P.mark (ω a) (η a)
  have hw : P.windowScore U s x (ω ∘ π) (extendPeriod π η) = ∑ a ∈ U.image π, f a := by
    rw [Finset.sum_image hp]
    rfl
  have hu := Finset.subset_univ (U.image π)
  rw [hw, P.score_apply, ← Finset.sum_sdiff hu]
  change |(∑ a ∈ Finset.univ \ U.image π, f a) + (∑ a ∈ U.image π, f a) -
    (∑ a ∈ U.image π, f a)| ≤ _
  rw [add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ Finset.univ \ U.image π, 2 * B := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [two_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hmark _ _))
      rw [abs_mul, abs_of_nonneg hs]
      exact (mul_le_mul_of_nonneg_left (hlin _) hs).trans (mul_le_of_le_one_left hB hs')
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hu,
        Nat.cast_sub (Finset.card_le_card hu), Finset.card_univ, Finset.card_image_of_injOn hp,
        mul_comm]

theorem logTilt_window_le_torus (hg : IsGibbsState β ν) (r : ℕ) (π : Site →+ T)
    (hp : Set.InjOn π (neighborhood (box (r + 1)) : Set Site))
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hB : 0 ≤ B)
    (hlin : ∀ v, |P.linear x v| ≤ B) (hmark : ∀ j v, |P.mark j v| ≤ B)
    (ω : T → Option (Fin 3)) :
    Length.logTilt ν.toMeasure (P.windowScore (box (r + 1)) s x (ω ∘ π)) ≤
      Length.logTilt (torusLaw N β π).toMeasure (P.score s x ω) +
        248 * |β| * ((box (r + 1) \ box r).card : ℝ) +
        2 * B * ((Fintype.card T : ℝ) - (box (r + 1)).card) := by
  let U := box (r + 1)
  let V := P.windowScore U s x (ω ∘ π)
  let d := 2 * B * ((Fintype.card T : ℝ) - U.card)
  have hv : Continuous V := P.continuous_windowScore _ _ _ _
  have hd : DependsOn (fun σ => Real.exp (V σ)) (U : Set Site) :=
    fun _ _ h => congrArg Real.exp (P.dependsOn_windowScore U s x (ω ∘ π) h)
  have hi := Infrared.integral_le_torus hg r hp hv.rexp (fun _ => (Real.exp_pos _).le) hd
  rw [torusState, integral_periodLaw π _ hv.rexp] at hi
  have hc := (P.continuous_score s x ω).rexp
  have ht : (∫ η, Real.exp (V (extendPeriod π η)) ∂(torusLaw N β π).toMeasure) ≤
      Real.exp d * ∫ η, Real.exp (P.score s x ω η) ∂(torusLaw N β π).toMeasure := by
    rw [← integral_const_mul]
    refine integral_mono ((hv.rexp.comp (continuous_extendPeriod N π)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ((hc.const_mul (Real.exp d)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) ?_
    intro η
    dsimp only
    rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add]
    refine (le_abs_self _).trans ?_
    rw [abs_sub_comm]
    exact P.abs_score_sub_windowScore_le U π (hp.mono (subset_neighborhood U)) hs hs' hB
      hlin hmark ω η
  have hpos : 0 < ∫ σ, Real.exp (V σ) ∂ν.toMeasure :=
    integral_exp_pos (hv.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hp' : 0 < ∫ η, Real.exp (P.score s x ω η) ∂(torusLaw N β π).toMeasure :=
    integral_exp_pos (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hl := Real.log_le_log hpos (hi.trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le))
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (Real.exp_pos _) hp').ne',
    Real.log_mul (Real.exp_pos _).ne' hp'.ne', Real.log_exp, Real.log_exp] at hl
  exact hl.trans_eq (by unfold Length.logTilt d U; ac_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
