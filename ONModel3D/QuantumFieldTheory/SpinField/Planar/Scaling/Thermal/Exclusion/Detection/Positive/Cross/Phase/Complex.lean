module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform.Dilation

/-! Recover characteristic functions by recombining the two
bounded components on the same finite charged measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical Uniqueness
open scoped Topology
open Wall (Pair vacuum)
open Wall.Separation

variable {ι : Type} {l : Filter ι} {j : ι → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {s t : ℝ} (h : Realizes ν S p u Q)

theorem integral_phase (hS : IsRawField S) (f : ι → Pair) (g : Annulus t) (i : ι) :
    Dose.Uniform.phase h j f g.val i =
    ∫ σ, Window.exponential g.val (Restriction.vector h t (j i) σ) ∂(fieldMeasure (f i)).toMeasure := by
  change _ = ∫ σ, _ ∂vacuum.withDensity (fun σ => ENNReal.ofReal ((f i).source σ))
  rw [integral_withDensity_eq_integral_toReal_smul (f i).source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal ((f i).source_nonneg σ)]
  exact congrArg ((f i).source σ • ·) (congrArg
    (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) (Restriction.vector_eq h t (j i) hS σ g).symm)

theorem integral_part (hS : IsRawField S) (f : ι → Pair) (g : Annulus t) (i : ι) (e : Bool) :
    part e (Dose.Uniform.phase h j f g.val i) =
      2 * (∫ σ, component h j e g i σ ∂(fieldMeasure (f i)).toMeasure) -
      ∫ _ : SpinConfiguration 2, (1:ℝ) ∂(fieldMeasure (f i)).toMeasure := by
  have hi : Integrable (fun σ => Window.exponential g.val (Restriction.vector h t (j i) σ))
      (fieldMeasure (f i)).toMeasure :=
    ((Window.exponential g.val).continuous.comp (Restriction.vector_continuous h t (j i))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (component h j e g i) (fieldMeasure (f i)).toMeasure :=
    (component h j e g i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_phase h hS,← (part e).integral_comp_comm hi,← integral_const_mul,
    ← integral_sub (hj.const_mul _) (integrable_const _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [component,ContinuousMap.coe_mk]
  ring

theorem complex_zero {f : ι → ℂ}
    (hp : ∀ e, Tendsto (fun i => part e (f i)) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp (hp false)
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp (hp true)
  have ht := hr.add (hi.mul_const Complex.I)
  rw [Complex.ofReal_zero,zero_mul,zero_add] at ht
  exact ht.congr fun i => Complex.re_add_im (f i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase
end
