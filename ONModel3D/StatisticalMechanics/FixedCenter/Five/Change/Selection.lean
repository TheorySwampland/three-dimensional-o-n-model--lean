module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Gradient
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Result

/-! Integrability under measurable selection from finitely many possible
sets of exceptional sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Set

theorem integrable_selected {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    {μ : Measure X} {B : X → Y} (hB : Measurable B)
    (F : Y → X → ℝ) (hF : ∀ y, Integrable (F y) μ) :
    Integrable (fun x => F (B x) x) μ := by
  classical
  have h1 (y : Y) := (hF y).indicator (hB (measurableSet_singleton y))
  have h2 := integrable_finsetSum Finset.univ fun y _ => h1 y
  refine h2.congr (ae_of_all _ fun x => ?_)
  simp [Set.indicator]

variable {ι E : Type} [Fintype ι] [Fintype E] {ρ : Measure (ι → ℝ)} [IsFiniteMeasure ρ]
  {B : (ι → ℝ) → Finset ι} {d : ι → ℝ} {u v : E → ι} {J : E → ℝ} {D : ℝ}

theorem integrable_count (hB : Measurable B) :
    Integrable (fun x => ((B x).card : ℝ)) ρ :=
  integrable_selected hB (fun T _ => T.card) fun _ => integrable_const _

variable [DecidableEq ι]

theorem integrable_G (h : Network u v J D) (t : E → ℝ) (b : ℝ)
    (hρ : ∀ᵐ x ∂ρ, x ∈ Icc 0 d) (hB : Measurable B) (i : ι) :
    Integrable (fun x => Amplify.G u v J t b d (B x) x i) ρ :=
  integrable_selected hB (fun T x => Amplify.G u v J t b d T x i)
    fun T => Transport.integrable_on_box hρ (Amplify.continuous_G h t b d T i).continuousOn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
