module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Continuity

/-! The prior is allowed to vary weakly on a finite table, together
with the report value. The same absolute-moment argument handles all
the posterior expectations in a score cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

open TopologicalSpace

variable {A E I : Type} [TopologicalSpace A] [TopologicalSpace E]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [PseudoMetrizableSpace A] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [PseudoMetrizableSpace E] [Fintype I]
    {P : A → ProbabilityMeasure E} {c B : ℝ}
    {S : I × Fin 2 → E → ℝ} {V : I → Axis → Fin 2 → E → ℝ}

abbrev Values (I : Type) := I × Fin 2 → ℝ

structure Prior (P : A → ProbabilityMeasure E) (S : I × Fin 2 → E → ℝ)
    (V : I → Axis → Fin 2 → E → ℝ) (c B : ℝ) : Prop where
  continuous : Continuous P
  rate : 0 < c
  size : 1 ≤ B
  signal : ∀ i, Continuous (S i)
  velocity : ∀ i b j, Continuous (V i b j)
  signal_bound : ∀ a i, Controlled (P a) c B (S i)
  velocity_bound : ∀ a i b j, Controlled (P a) c B (V i b j)

namespace Prior

variable (h : Prior P S V c B)
include h

omit [Fintype I] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [PseudoMetrizableSpace A] [SecondCountableTopology E] [PseudoMetrizableSpace E] in
theorem score_tame (i : I) (b : Axis) :
    Tame (fun t : A × Values I => P t.1)
      (fun t => score S V t.2 i b) := by
  let Q := fun t : A × Values I => P t.1
  have hs (u) : Tame Q (fun _ => S u) := Tame.controlled h.rate h.size
    ((h.signal u).comp continuous_snd) (fun t => h.signal_bound t.1 u)
  have hv (j) : Tame Q (fun _ => V i b j) := Tame.controlled h.rate h.size
    ((h.velocity i b j).comp continuous_snd) (fun t => h.velocity_bound t.1 i b j)
  have ht (j) := ((Tame.parameter Q ((continuous_apply (i,j)).comp continuous_snd)).sub
    (hs (i,j))).mul (hv j)
  change Tame Q (fun t x => score S V t.2 i b x)
  simp only [score,Fin.sum_univ_two]
  exact (ht 0).add (ht 1)

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [PseudoMetrizableSpace A] [SecondCountableTopology E] [PseudoMetrizableSpace E] in
theorem likelihood_tame :
    Tame (fun t : A × Values I => P t.1) (fun t => likelihood S t.2) := by
  refine (Tame.constant _ 1).dominated ?_ ?_
  · unfold Function.uncurry likelihood
    exact ((continuous_finsetSum _ fun u _ =>
      (((continuous_apply u).comp continuous_fst.snd).sub
        ((h.signal u).comp continuous_snd)).pow 2).neg.div_const _).rexp
  · intro t x
    rw [abs_of_pos (likelihood_pos _ _ _),abs_one]
    exact likelihood_le_one _ _ _

theorem posterior_continuous {F : A × Values I → E → ℝ}
    (hf : Tame (fun t : A × Values I => P t.1) F) :
    Continuous (fun t : A × Values I => posterior (P t.1) S t.2 (F t)) := by
  have hp : Continuous fun t : A × Values I => P t.1 := h.continuous.comp continuous_fst
  have ht := h.likelihood_tame
  exact ((hf.mul ht).integral hp).div (ht.integral hp)
    (fun t => (evidence_pos (P t.1) (fun i => (h.signal i).measurable) t.2).ne')

theorem mixed_continuous : ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis),
    Continuous (fun t : A × Values I => mixed (P t.1) S V t.2 n i b) := by
  have X := h.score_tame
  have h₁ (i b) := h.posterior_continuous (X i b)
  have h₂ (i j b d) := h.posterior_continuous ((X i b).mul (X j d))
  have h₃ (i j k b d e) := h.posterior_continuous (((X i b).mul (X j d)).mul (X k e))
  rintro (_ | (_ | (_ | (_ | n)))) i b
  · exact continuous_const
  · exact continuous_const
  · exact (h₂ (i 0) (i 1) (b 0) (b 1)).sub ((h₁ (i 0) (b 0)).mul (h₁ (i 1) (b 1)))
  · have hx := h₁ (i 0) (b 0)
    have hy := h₁ (i 1) (b 1)
    have hz := h₁ (i 2) (b 2)
    exact ((((h₃ (i 0) (i 1) (i 2) (b 0) (b 1) (b 2)).sub
      ((h₂ (i 0) (i 1) (b 0) (b 1)).mul hz)).sub
      ((h₂ (i 0) (i 2) (b 0) (b 2)).mul hy)).sub
      ((h₂ (i 1) (i 2) (b 1) (b 2)).mul hx)).add
      (((continuous_const.mul hx).mul hy).mul hz)
  · exact continuous_const

open Grid

theorem mean_continuous (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    Continuous (fun t : A × Values I => meanMixed (P t.1) S V n i b t.2) := by
  have hm := h.mixed_continuous n i b
  have ht : Continuous (twelfth (J := I × Fin 2)) :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).pow 12
  refine continuous_iff_continuousAt.mpr fun y => ?_
  let C := mixedCost c B ^ 2 * (5 * dimension I) ^ 6
  have hC : 0 ≤ C := by unfold C; positivity
  let H (ξ : Values I) := 1 + C * (1 + (twelfth y.2 + 1) + twelfth ξ)
  have hi : Integrable H (noise I) :=
    (integrable_const _).add (((integrable_const _).add (noise_integral I).1).const_mul _)
  have hh (t : A × Values I) :
      Continuous (fun ξ => mixed (P t.1) S V (t.2+ξ) n i b) :=
    hm.comp (continuous_const.prodMk (continuous_const.add continuous_id))
  unfold meanMixed
  refine continuousAt_of_dominated (bound := H)
    (Eventually.of_forall fun t => (hh t).aestronglyMeasurable) ?_ hi
    (Eventually.of_forall fun ξ => (hm.comp (continuous_fst.prodMk
      (continuous_snd.add continuous_const))).continuousAt)
  filter_upwards [((ht.comp continuous_snd).continuousAt (x := y)).eventually
    (gt_mem_nhds (lt_add_one (twelfth y.2)))] with t ht'
  refine Eventually.of_forall fun ξ => ?_
  rw [Real.norm_eq_abs]
  let w := mixed (P t.1) S V (t.2 + ξ) n i b
  have hu : |w| ≤ 1 + w ^ 2 := by nlinarith [sq_abs w,sq_nonneg (|w| - 1)]
  exact hu.trans (add_le_add_right
    ((mixed_sq_noise h.rate h.size (h.signal_bound t.1) (h.velocity_bound t.1)
      n i b t.2 ξ).trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (add_le_add_right (show twelfth t.2 < twelfth y.2 + 1 from ht').le _)
          _) hC)) _)

def read (P : A → ProbabilityMeasure E) (S : I × Fin 2 → E → ℝ)
    (V : I → Axis → Fin 2 → E → ℝ) (n : ℕ) (i : Fin n → I) (b : Fin n → Axis)
    (a : A) (x : E) : ℝ :=
  meanMixed (P a) S V n i b (fun u => S u x)

theorem read_tame (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) : Tame P (read P S V n i b) := by
  have hs (u) : Tame P (fun _ => S u) := Tame.controlled h.rate h.size
    ((h.signal u).comp continuous_snd) (fun t => h.signal_bound t u)
  have ht : Tame P (fun _ x => twelfth fun u => S u x) :=
    Tame.sum (T := fun u _ x => S u x ^ 12) Finset.univ fun u => (hs u).pow 12
  let C := mixedCost c B ^ 2 * (5 * dimension I) ^ 6
  let D := (Fintype.card (I × Fin 2) : ℝ) * noiseMoment
  have he := (Tame.constant P 1).add ((Tame.constant P C).mul
    (((Tame.constant P 1).add ht).add (Tame.constant P D)))
  refine he.dominated ((h.mean_continuous n i b).comp
    (continuous_fst.prodMk ((continuous_pi h.signal).comp continuous_snd))) ?_
  intro a x
  let v := read P S V n i b a x
  have hu : |v| ≤ 1 + v^2 := by nlinarith [sq_abs v,sq_nonneg (|v|-1)]
  exact hu.trans ((add_le_add_right (meanMixed_sq h.rate h.size
    (h.signal_bound a) (h.velocity_bound a) n i b (fun u => S u x)) _).trans (le_abs_self _))

end Prior

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
