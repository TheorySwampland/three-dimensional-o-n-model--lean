module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cubic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-! Extend a finite-window reflection inequality from continuous to
square-integrable observables without enlarging the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (ReflectionPositive)
open scoped Topology InnerProductSpace Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {H : Set Site} {θ : Site → Site}

def ContinuousReflection (ν : ProbabilityMeasure (SpinConfiguration N)) (H : Set Site)
    (θ : Site → Site) : Prop :=
  ∀ A : Set Site, A.Finite → A ⊆ H → ∀ F : SpinConfiguration N → ℝ,
    Continuous F → DependsOn F A → 0 ≤ ∫ σ, F σ * F (σ ∘ θ) ∂ν.toMeasure

private theorem inner_pullbacks {X : Type} [MeasurableSpace X] {ρ : Measure X}
    {f g : SpinConfiguration N → X}
    (hf : MeasurePreserving f ν.toMeasure ρ) (hg : MeasurePreserving g ν.toMeasure ρ)
    (u : Lp ℝ 2 ρ) {F : X → ℝ} (hu : u =ᵐ[ρ] F) :
    ⟪Lp.compMeasurePreserving f hf u, Lp.compMeasurePreserving g hg u⟫_ℝ =
      ∫ σ, F (f σ) * F (g σ) ∂ν.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have h1 := (Lp.coeFn_compMeasurePreserving u hf).trans
    (hu.comp_tendsto hf.quasiMeasurePreserving.tendsto_ae)
  have h2 := (Lp.coeFn_compMeasurePreserving u hg).trans
    (hu.comp_tendsto hg.quasiMeasurePreserving.tendsto_ae)
  filter_upwards [h1,h2] with σ hσ hτ
  rw [Real.inner_apply, hσ, hτ]
  rfl

/-- Restrict both configurations to the same window. The pullbacks
from its marginal are isometries into the original real Hilbert space. -/
theorem ContinuousReflection.reflectionPositive (h : ContinuousReflection ν H θ)
    (hr : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ θ) ν.toMeasure ν.toMeasure) :
    ReflectionPositive ν.toMeasure H θ := by
  intro A hA hH F hF
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let P (σ : SpinConfiguration N) (x : Site) := if x ∈ A then σ x else s
  have hc : Continuous P := by
    apply continuous_pi
    intro x
    by_cases hx : x ∈ A
    · simpa only [P,ite_eq_left hx] using (continuous_apply x :
        Continuous fun σ : SpinConfiguration N => σ x)
    · simp only [P,ite_eq_right hx]
      exact continuous_const
  have hP : DependsOn P A := by
    intro σ τ he
    funext x
    by_cases hx : x ∈ A
    · simp [P,hx,he x hx]
    · simp [P,hx]
  let ρ := ν.toMeasure.map P
  have h1 : MeasurePreserving P ν.toMeasure ρ := ⟨hc.measurable,rfl⟩
  have h2 := h1.comp hr
  have hinner (u : Lp ℝ 2 ρ) :
      0 ≤ ⟪Lp.compMeasurePreserving P h1 u, Lp.compMeasurePreserving _ h2 u⟫_ℝ := by
    refine (ContinuousMap.toLp_denseRange ℝ ρ ℝ (p := 2) (by norm_num)).induction_on u ?_ ?_
    · exact isClosed_le continuous_const
        ((Lp.isometry_compMeasurePreserving h1).continuous.inner
          (Lp.isometry_compMeasurePreserving h2).continuous)
    · intro G
      rw [inner_pullbacks h1 h2 _ (ContinuousMap.coeFn_toLp ρ G)]
      exact h A hA hH (G ∘ P) (G.continuous.comp hc) (fun _ _ he => congrArg G (hP he))
  have he : F ∘ P = F := by
    funext σ
    exact hF.dependsOn (fun x hx => by simp [P,hx])
  have hm : MemLp F 2 ρ := (memLp_map_measure_iff hF.measurable.aestronglyMeasurable
    hc.measurable.aemeasurable).mpr (by rw [he]; exact hF.memLp)
  have hi := hinner (hm.toLp F)
  rw [inner_pullbacks h1 h2 _ hm.coeFn_toLp] at hi
  simpa only [Function.comp_apply, show ∀ σ, F (P σ) = F σ from congrFun he] using hi

/-- Only continuous integrals on fixed windows are needed for passage to
a thermodynamic limit. The threshold may depend on the window. -/
theorem continuousReflection_of_tendsto {ι : Type} {l : Filter ι} [l.NeBot]
    {u : ι → ProbabilityMeasure (SpinConfiguration N)}
    (hu : Tendsto u l (𝓝 ν))
    (h : ∀ A : Set Site, A.Finite → A ⊆ H → ∀ F : SpinConfiguration N → ℝ,
      Continuous F → DependsOn F A →
        ∀ᶠ k in l, 0 ≤ ∫ σ, F σ * F (σ ∘ θ) ∂(u k).toMeasure) :
    ContinuousReflection ν H θ := by
  intro A hA hH F hc hd
  have hr : Continuous fun σ : SpinConfiguration N => σ ∘ θ :=
    continuous_pi fun x => continuous_apply (θ x)
  let G : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => F σ * F (σ ∘ θ),hc.mul (hc.comp hr)⟩
  exact ge_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto ν).comp hu)
    (h A hA hH F hc hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
