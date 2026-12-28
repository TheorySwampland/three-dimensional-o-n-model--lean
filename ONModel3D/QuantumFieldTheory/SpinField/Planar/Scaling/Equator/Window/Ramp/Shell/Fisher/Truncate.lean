module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Noise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An integrated tail estimate for a new Gaussian table given
the old one and the pinned spins. The only spin moments are fourth
moments of the joint posterior means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open Stress.Fixed.Construction.Posterior
open Window.Bridge.Channel (Data extend)

variable {I E K L : Type} [Fintype I] [Fintype E] [Fintype K] [Fintype L] [DecidableEq I]
    (A : Bridge.Channel I K) (B : Bridge.Channel I L)
    (g : NonGaussian.Bridge.Graph I E) (S : Finset I) {t : ℝ}

def fourth (j : L) (q : Data I (K ⊕ L)) :=
  B.amp j ^ 4 * (A.join B).value g S (coord (B.color j) (B.atSite j)) q ^ 4

theorem fourth_integrable (j : L) :
    Integrable (fourth A B g S j) ((A.join B).joint g S).toMeasure :=
  ((A.join B).value_integrable g S (coord_cont _ _) (Bridge.Channel.coord_bound _ _) 4).const_mul _

private theorem fourth_eq (p : Data I K) (j : L) (z : L → ℝ) :
    (∫ x, B.scalar S p.1 j x ∂Precision.post (A.family g S p) (B.scalar S p.1) z)^4 =
      fourth A B g S j (extend p z) := by
  let F := fun σ => B.amp j * coord (B.color j) (B.atSite j) σ
  have he : (∫ x, B.scalar S p.1 j x ∂Precision.post (A.family g S p) (B.scalar S p.1) z) =
      (A.join B).forecast g S p.1 (Sum.elim p.2 z) F := by
    rw [Bridge.Channel.forecast, Bridge.Channel.posterior,A.join_input]
    exact Bridge.Joined.successive (Bridge.hidden g S p.1).toMeasure
      (A.input_cont S p.1).measurable (B.input_cont S p.1).measurable p.2 z
      (fun η => F (LayerBridge.Capacity.splice S η p.1))
  rw [he]
  simp only [fourth,Bridge.Channel.value,Bridge.Channel.extend,Bridge.Channel.forecast,
    F,integral_const_mul,mul_pow]

private def reserve (t : ℝ) (q : Data I (K ⊕ L)) :=
  (8 + (2 * Fintype.card L) * ∑ j, fourth A B g S j q) - tail t (change A B g S q)

private theorem given_reserve (ht : 0 < t) (p : Data I K) :
    0 ≤ ∫ z, reserve A B g S t (extend p z)
      ∂Heat.observed (A.family g S p).toMeasure (B.input S p.1) 1 := by
  let μ := A.family g S p
  let f := B.scalar S p.1
  let M := Heat.observed μ.toMeasure (B.input S p.1) 1
  let h := fun j => B.scalar_cont S p.1 j
  have hp : IsProbabilityMeasure M := Heat.probability_observed _ (B.input_cont S p.1).measurable 1
  have hr : Integrable (remainder μ f) M ∧ (∫ z, remainder μ f z ∂M) ≤ 4 :=
    remainder_le μ (fun i => (h i).measurable)
  by_cases hi : Integrable (fun z => reserve A B g S t (extend p z)) M
  · have hz (z : L → ℝ) : 8 - 2 * remainder μ f z ≤ reserve A B g S t (extend p z) := by
      have hh := tail_le ht (change A B g S (extend p z))
      have hx : max (change A B g S (extend p z)) 0 = plus μ f z := by
        rw [change_eq]; rfl
      rw [hx] at hh
      have hk := plus_sq (A.family g S p) (B.scalar_cont S p.1) z
      simp_rw [fourth_eq] at hk
      unfold reserve
      change _ ≤ 2 * remainder μ f z + _ at hk
      linarith only [hh,hk]
    refine le_trans ?_ (integral_mono ((integrable_const (8:ℝ)).sub (hr.1.const_mul 2)) hi hz)
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const _) (hr.1.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul]
    linarith only [hr.2]
  rw [integral_undef hi]

theorem change_tail (hi : Integrable (change A B g S) ((A.join B).joint g S).toMeasure)
    (ht : 0 < t) :
    (∫ q, tail t (change A B g S q) ∂((A.join B).joint g S).toMeasure) ≤
      8 + (2 * Fintype.card L) *
        ∑ j, B.amp j ^ 4 * (A.join B).estimate g S (coord (B.color j) (B.atSite j)) 4 := by
  let P := ((A.join B).joint g S).toMeasure
  have hs : Integrable (fun q => ∑ j, fourth A B g S j q) P :=
    integrable_finsetSum _ fun j _ => fourth_integrable A B g S j
  have hk : Integrable (fun q => 8 + (2 * Fintype.card L) * ∑ j, fourth A B g S j q) P :=
    (integrable_const _).add (hs.const_mul _)
  have hu : Integrable (reserve A B g S t) P := hk.sub (tail_integrable hi t)
  have he : 0 ≤ ∫ q, reserve A B g S t q ∂P := by
    rw [A.extend_integral B g S hu]
    exact integral_nonneg fun p => given_reserve A B g S ht p
  unfold reserve at he
  rw [integral_sub hk (tail_integrable hi t), integral_add (integrable_const _)
    (hs.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ (fun j _ => fourth_integrable A B g S j)] at he
  simp only [fourth,integral_const_mul] at he
  exact sub_nonneg.mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
