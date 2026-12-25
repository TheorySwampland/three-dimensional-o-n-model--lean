module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Torus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Kernel

/-! The mixture of the open chains of the XY models over the transverse
configuration of a finite torus, large-charge/orderhit.md. A mark at `x` is
the occupied time multiplied by the squared radius at `x`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
open QuantumFieldTheory.SpinField.Critical.Charge
open QuantumFieldTheory.SpinField.Critical.Charge.Needle
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation (law time time_bound time_measurable)

theorem continuous_coupling {I E : Type} [Fintype I] [Fintype E] (q : E → XY.Charge I)
    (p : XY.Charge I) : Continuous fun A : E → ℝ => XY.coefficient q A p := by
  simp only [← XY.Current.insertion_generating,XY.Current.generating]
  refine (XY.Current.insertion p).continuous.comp (NormedSpace.exp_continuous.comp ?_)
  exact continuous_finsetSum _ fun d _ =>
    ((continuous_apply d.1).div_const 2).smul continuous_const

theorem continuous_partition {I E : Type} [Fintype I] [Fintype E] (q : E → XY.Charge I) :
    Continuous fun A : E → ℝ => XY.partition q A 1 := by
  simpa only [XY.coefficient_one] using continuous_coupling q 1

variable {N : ℕ+} {i j : Fin N} {T : Type} [AddCommGroup T] [Fintype T] {β : ℝ}

omit [Fintype T] in
theorem continuous_phase (i j : Fin N) (β : ℝ) (π : Site →+ T) :
    Continuous fun u : T → Disc i j => phaseCoupling β π u :=
  continuous_pi fun e => continuous_const.mul
    (((continuous_discRadius i j).comp (continuous_apply e.1)).mul
      ((continuous_discRadius i j).comp (continuous_apply (Needle.target π e))))

theorem continuous_density (i j : Fin N) (β : ℝ) (π : Site →+ T) :
    Continuous fun u : T → Disc i j => density β π u := by
  have he : Continuous fun u : T → Disc i j => transverseEnergy π u :=
    continuous_finsetSum _ fun e _ =>
      (continuous_subtypeVal.comp (continuous_apply e.1)).inner (𝕜 := ℝ)
        (continuous_subtypeVal.comp (continuous_apply (Needle.target π e)))
  exact ((continuous_const.mul he).rexp.mul
    ((continuous_partition (phaseEdge π)).comp (continuous_phase i j β π))).div_const _

/-- The contribution of a transverse configuration to a table. -/
def moment (β : ℝ) (π : Site →+ T) (P M : Multiset Site) (u : T → Disc i j) : ℝ :=
  density β π u * (radii π u P * radii π u M) *
    XY.fourier (phaseEdge π) (phaseCoupling β π u) (character π P / character π M)

theorem integrable_moment (i j : Fin N) (β : ℝ) (π : Site →+ T) (P M : Multiset Site) :
    Integrable (moment (i := i) (j := j) β π P M) (discProduct i j T) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
  refine ((continuous_density i j β π).mul
    ((continuous_radii i j π P).mul (continuous_radii i j π M))).mul ?_
  exact ((continuous_coupling _ _).comp (continuous_phase i j β π)).div
    ((continuous_partition _).comp (continuous_phase i j β π)) fun _ => (XY.partition_pos _ _ _).ne'

/-- The weight of the chains from `a` to `b`. -/
def weight (β : ℝ) (π : Site →+ T) (a b : Site) (u : T → Disc i j) : ℝ :=
  density β π u * (discRadius (u (π a)) * discRadius (u (π b)))

theorem weight_nonneg (β : ℝ) (π : Site →+ T) (a b : Site) (u : T → Disc i j) :
    0 ≤ weight β π a b u :=
  mul_nonneg (density_nonneg β π u) (mul_nonneg (discRadius_nonneg _) (discRadius_nonneg _))

theorem continuous_weight (i j : Fin N) (β : ℝ) (π : Site →+ T) (a b : Site) :
    Continuous (weight (i := i) (j := j) β π a b) :=
  (continuous_density i j β π).mul
    (((continuous_discRadius i j).comp (continuous_apply (π a))).mul
      ((continuous_discRadius i j).comp (continuous_apply (π b))))

variable [DecidableEq T]

theorem measurable_jump (hβ : 0 ≤ β) (i j : Fin N) (π : Site →+ T) (a b : T) :
    Measurable fun u : T → Disc i j => (graph hβ π u).jump a b := by
  refine Finset.measurable_sum _ fun d _ => ?_
  change Measurable fun u : T → Disc i j =>
    if (graph hβ π (0 : T → Disc i j)).tail d = a ∧ (graph hβ π (0 : T → Disc i j)).head d = b
      then phaseCoupling β π u d.1 / 2 else 0
  split
  · exact (((continuous_apply d.1).comp (continuous_phase i j β π)).div_const 2).measurable
  · exact measurable_const

omit [DecidableEq T] in
theorem measurable_vacuum (hβ : 0 ≤ β) (i j : Fin N) (π : Site →+ T) :
    Measurable fun p : (T → Disc i j) × (T → ℝ) => vacuum (graph hβ π p.1) p.2 := by
  refine Continuous.measurable ((continuous_partition (phaseEdge π)).comp ?_)
  exact continuous_pi fun e => (((continuous_apply e).comp
    ((continuous_phase i j β π).comp continuous_fst)).mul
      ((continuous_apply e.1).comp continuous_snd).sqrt).mul
        ((continuous_apply (Needle.target π e)).comp continuous_snd).sqrt

/-- The joint law of the transverse configuration and of the chain. -/
def joint (hβ : 0 ≤ β) (i j : Fin N) (π : Site →+ T) (a b : Site) :
    Measure ((T → Disc i j) × History T) :=
  ((discProduct i j T).withDensity fun u => ENNReal.ofReal (weight β π a b u)) ⊗ₘ
    chain (measurable_jump hβ i j π) (measurable_vacuum hβ i j π) (π a) (π b)

omit [DecidableEq T] in
instance finite_weight (β : ℝ) (i j : Fin N) (π : Site →+ T) (a b : Site) :
    IsFiniteMeasure ((discProduct i j T).withDensity fun u => ENNReal.ofReal (weight β π a b u)) :=
  isFiniteMeasure_withDensity_ofReal
    ((continuous_weight i j β π a b).integrable_of_hasCompactSupport (.of_compactSpace _)).2

instance finite_joint (hβ : 0 ≤ β) (i j : Fin N) (π : Site →+ T) (a b : Site) :
    IsFiniteMeasure (joint hβ i j π a b) := by
  unfold joint
  infer_instance

section Integral

variable (hβ : 0 ≤ β) (π : Site →+ T) (a b : Site) {f : (T → Disc i j) × History T → ℝ} {C : ℝ}

theorem integrable_joint (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ C) :
    Integrable f (joint hβ i j π a b) :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

theorem integrable_inner (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ C) :
    Integrable (fun u => weight β π a b u * ∫ h, f (u,h) ∂law (graph hβ π u) (π a) (π b))
      (discProduct i j T) := by
  have hj := integrable_joint hβ (i := i) (j := j) π a b hf hb
  rw [joint,Measure.compProd] at hj
  have hi := hj.integral_compProd
  rw [Kernel.const_apply] at hi
  have hm := (continuous_weight i j β π a b).measurable.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  refine hi.congr (Eventually.of_forall fun u => ?_)
  simp only [ENNReal.toReal_ofReal (weight_nonneg β π a b u),smul_eq_mul]
  rfl

theorem integral_joint (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ C) :
    (∫ p, f p ∂joint hβ i j π a b) =
      ∫ u, weight β π a b u * ∫ h, f (u,h) ∂law (graph hβ π u) (π a) (π b) ∂discProduct i j T := by
  have hm := (continuous_weight i j β π a b).measurable.ennreal_ofReal
  rw [joint,Measure.integral_compProd (integrable_joint hβ π a b hf hb),
    integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [ENNReal.toReal_ofReal (weight_nonneg β π a b u),smul_eq_mul]
  rfl

end Integral

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain
end
