module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Uniform
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Bounded
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Entropy
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Wired
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Result

/-! Use the finite-block entropy bound for the wired reference on any
padded observation set. No continuity of an angular coordinate at zero
radius is assumed, os/vector/bridge.md, lines 21–35, 61–69. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram Prism LayerChain
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {i j : Fin N} {k : Fin 3} {β E ε : ℝ}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)} {B D : Finset Site}

def wiredAngles (hij : i ≠ j) (β : ℝ) (D : Finset Site) : AngleLaw i j D where
  density := Patch.wiredDensity hij β D
  continuous := Patch.continuous_wiredDensity hij β D
  pos := Patch.wiredDensity_pos hij β D
  one := Patch.integral_wiredDensity_one hij β D

theorem integral_wired (hij : i ≠ j) (β : ℝ) (D : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (H : C(SpinConfiguration N,ℝ))
    (hH : ∀ σ τ, (∀ x ∈ D, σ x = τ x) → H σ = H τ) :
    (∫ σ, H σ ∂((wiredAngles hij β D).update hij μ).toMeasure) =
      ∫ σ, H σ ∂(Patch.common hij (Amplitude.alignedUpdate hij β D μ)).toMeasure := by
  rw [AngleLaw.integral_update,Patch.integral_wiredDensity hij β D μ H hH]
  rfl

theorem wired_bound (hij : i ≠ j) (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ {B D : Finset Site}, (∀ x ∈ B, Patch.cell w x ⊆ D) →
      Patch.TestBound B μ ((wiredAngles hij β D).update hij μ) (ε * B.card) := by
  filter_upwards [Patch.common_entropy hij hβ hm ht hg hε] with w hw
  intro B D hd H hc hH
  have hb : B ⊆ D := fun x hx => hd x hx (Patch.self_mem_cell w x)
  let F : C(SpinConfiguration N,ℝ) := ⟨fun σ => Real.exp (H σ),hc.rexp⟩
  have he := integral_wired hij β D μ F (fun σ τ h =>
    congrArg Real.exp (hH σ τ (fun x hx => h x (hb hx))))
  simp only [F,ContinuousMap.coe_mk] at he
  rw [he]
  exact (hw hd).1 H hc hH

/-- Bounded versions of the row density relative to the product sphere law. -/
structure RowDensity (B : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration N)) where
  q : Pattern N B → ℝ
  measurable : Measurable q
  minVal : ℝ
  maxVal : ℝ
  pos : 0 < minVal
  bounds : ∀ x, q x ∈ Set.Icc minVal maxVal
  integral : ∀ F : C(Pattern N B,ℝ), (∫ x, F x ∂(rowLaw B ν).toMeasure) =
    ∫ x, F x * q x ∂reference N B

theorem AngleLaw.row_density (P : AngleLaw i j D) (hij : i ≠ j)
    (hg : IsGibbsState β μ) (g : B ⊆ D) : Nonempty (RowDensity B (P.update hij μ)) := by
  obtain ⟨c,C,hc,h⟩ := P.row_bounds hij hg g
  obtain ⟨q,hq,hb,he⟩ := exists_density_of_tests _ _ hc h
  exact ⟨⟨q,hq,c,C,hc,hb,he⟩⟩

namespace RowDensity

variable (P : RowDensity B ν)

theorem positive (x : Pattern N B) : 0 < P.q x := P.pos.trans_le (P.bounds x).1

theorem integrable : Integrable P.q (reference N B) :=
  Integrable.of_bound P.measurable.aestronglyMeasurable P.maxVal (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (P.positive x)]
    exact (P.bounds x).2)

theorem integrable_log (μ : ProbabilityMeasure (SpinConfiguration N)) :
    Integrable (fun x => Real.log (P.q x)) (rowLaw B μ).toMeasure :=
  integrable_log_density _ P.measurable P.pos P.bounds

theorem entropy_le (hg : IsGibbsState β μ) (h : Patch.TestBound B μ ν E) :
    (∫ x, Real.log (windowDensity N B (β,μ) x) - Real.log (P.q x)
      ∂(rowLaw B μ).toMeasure) ≤ E :=
  entropy_le_of_testBound hg h P.measurable P.pos P.bounds P.integral

theorem entropy_nonneg (hg : IsGibbsState β μ) :
    0 ≤ ∫ x, Real.log (windowDensity N B (β,μ) x) - Real.log (P.q x)
      ∂(rowLaw B μ).toMeasure :=
  entropy_nonneg_of_density hg P.measurable P.pos P.bounds P.integral

end RowDensity

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
