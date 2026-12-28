module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Outer
import Mathlib.Tactic.Linarith

/-! Linear response to a common boundary spin. The coefficient is
defined solely by the inner update, hence is independent of the chosen
reference. Its representation using the full-lattice density allows a
comparison on the full lattice even when the final update is local. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics LayerBridge.Exterior PhaseDiagram
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {μ : ProbabilityMeasure Ω} {A D : Finset Site} {F G : Ω → ℝ}

def inside (A : Finset Site) (F : Ω → ℝ) (x : Pattern 2 A) : ℝ :=
  F (fillRegion A XY.aligned x)

theorem continuous_inside (A : Finset Site) (hf : Continuous F) : Continuous (inside A F) :=
  hf.comp (continuous_fill A XY.aligned)

theorem inside_read (hs : DependsOn F (A : Set Site)) (σ : Ω) :
    inside A F (read A σ) = F σ :=
  hs fun i hi => by
    change i ∈ A at hi
    simp [fillRegion,hi,LayerBridge.Exterior.read]

def wall (β : ℝ) (D : Finset Site) (F : Ω → ℝ) (σ : Ω) : ℝ :=
  ∫ τ, F τ ∂(updateLaw β D σ).toMeasure

theorem continuous_wall (β : ℝ) (D : Finset Site) (hf : Continuous F) :
    Continuous (wall β D F) :=
  (ProbabilityMeasure.continuous_integral_continuousMap (⟨F,hf⟩ : C(Ω,ℝ))).comp
    (continuous_updateLaw 2 β D)

def first (β : ℝ) (D : Finset Site) (F : Ω → ℝ) (i : Fin 2) : ℝ :=
  2 * ∫ u : Spin 2, u.val i * wall β D F (fun _ => u) ∂sphereLaw 2

def linear (β : ℝ) (μ : ProbabilityMeasure Ω) (D : Finset Site) (F : Ω → ℝ)
    (v : Fin 2 → ℝ) :=
  (∫ σ, F σ ∂μ.toMeasure) + ∑ i, first β D F i * v i

theorem integral_inside (μ : ProbabilityMeasure Ω) (hf : Continuous F)
    (hs : DependsOn F (A : Set Site)) :
    (∫ x, inside A F x ∂base μ A) = ∫ σ, F σ ∂μ.toMeasure := by
  rw [base,integral_map (continuous_read _).measurable.aemeasurable
    (continuous_inside _ hf).aestronglyMeasurable]
  simp only [inside_read hs]

theorem wall_eq (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hf : Continuous F) (hs : DependsOn F (A : Set Site)) (σ : Ω) :
    (∫ x, inside A F x * channel β μ D A σ x ∂base μ A) = wall β D F σ := by
  rw [integral_channel hμ hA σ (continuous_inside _ hf)]
  simp only [inside_read hs,wall]

theorem first_eq (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hf : Continuous F) (hs : DependsOn F (A : Set Site)) (i : Fin 2) :
    (∫ x, inside A F x * wire β μ D A x i ∂base μ A) = first β D F i := by
  rw [integral_wire hμ hA (continuous_inside _ hf)]
  simp only [inside_read hs,first,wall]

theorem linear_eq (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hf : Continuous F) (hs : DependsOn F (A : Set Site)) (v : Fin 2 → ℝ) :
    (∫ x, inside A F x * model β μ D A v x ∂base μ A) = linear β μ D F v := by
  rw [model_integral _ _ _ _ _ (continuous_inside _ hf),integral_inside μ hf hs]
  simp only [linear,first_eq hμ hA hf hs]

theorem first_on (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hf : Continuous F) (hs : DependsOn F (A : Set Site)) (i : Fin 2) :
    first β D F i = ∫ σ, F σ * wire β μ D A (read A σ) i ∂μ.toMeasure := by
  rw [← first_eq hμ hA hf hs,base]
  erw [integral_map (continuous_read _).measurable.aemeasurable
    ((continuous_inside _ hf).mul (continuous_wire β μ D A i)).aestronglyMeasurable]
  simp only [Pi.mul_apply,inside_read hs]

theorem first_close (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hf : Continuous F) (hs : DependsOn F (A : Set Site))
    (hg : Continuous G) (ht : DependsOn G (A : Set Site))
    {b : ℝ} {i : Fin 2} (hw : ∀ x, |wire β μ D A x i| ≤ b) :
    |first β D F i - first β D G i| ≤ b * ∫ σ, |F σ - G σ| ∂μ.toMeasure := by
  have hc := (continuous_wire β μ D A i).comp (continuous_read A)
  rw [first_on hμ hA hf hs,first_on hμ hA hg ht]
  erw [← integral_sub ((hf.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hg.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (((hf.sub hg).abs.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul b) ?_)
  refine ae_of_all _ fun σ => ?_
  simp only [Pi.mul_apply,Function.comp_apply,← sub_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hw _) (abs_nonneg _)).trans_eq (mul_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
