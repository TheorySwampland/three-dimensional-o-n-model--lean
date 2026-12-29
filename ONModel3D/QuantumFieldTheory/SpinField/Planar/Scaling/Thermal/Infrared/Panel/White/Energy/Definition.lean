module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Split
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Prediction given finitely many exact angles. Unnormalized
finite measures allow additional finite outcomes to be fixed first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy

open MeasureTheory ProbabilityTheory StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Gap.Report (Test)
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

local instance : Nonempty Ω := ⟨PhaseDiagram.XY.aligned⟩

def posterior (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site) (σ : Ω) :
    ProbabilityMeasure Ω :=
  ⟨condDistrib id (read L) μ (read L σ),inferInstance⟩

def predict (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site) (f : Ω → ℝ) (σ : Ω) :=
  ∫ τ, f τ ∂(posterior μ L σ).toMeasure

def benefit (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site) (f : Ω → ℝ) :=
  ∫ σ, (predict μ L f σ)^2 ∂μ

def utility (μ : Measure Ω) (f q : Ω → ℝ) :=
  ∫ σ, 2*f σ*q σ - q σ^2 ∂μ

variable (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site) {f : Ω → ℝ} {A : ℝ}

theorem predict_test (hf : Test f A) : Test (predict μ L f) A :=
  (hf.averaged (condDistrib id (read L) μ)).comp (continuous_read L).measurable

theorem predict_local (f : Ω → ℝ) : DependsOn (predict μ L f) (L : Set Site) := by
  intro σ τ he
  have hr : read L σ = read L τ := funext fun i => he i i.property
  exact congrArg (fun y => ∫ ω, f ω ∂condDistrib id (read L) μ y) hr

theorem predict_eq (hf : Integrable f μ) :
    μ[f | MeasurableSpace.comap (read L) inferInstance] =ᵐ[μ] predict μ L f :=
  condExp_ae_eq_integral_condDistrib_id (continuous_read L).measurable hf

theorem predict_integral (hf : Integrable f μ) :
    (∫ σ, predict μ L f σ ∂μ) = ∫ σ, f σ ∂μ :=
  (integral_congr_ae (predict_eq μ L hf).symm).trans
    (integral_condExp (continuous_read L).measurable.comap_le)

theorem support :
    ∀ᵐ σ ∂μ, ∀ᵐ τ ∂(posterior μ L σ).toMeasure, ∀ i ∈ L, σ i = τ i := by
  have h := (continuous_read (N := 2) L).measurable
  have he : ∀ᵐ p ∂(μ.map (read L)) ⊗ₘ condDistrib id (read L) μ,
      p.1 = read L p.2 := by
    rw [compProd_map_condDistrib h.aemeasurable aemeasurable_id]
    exact ae_map_iff (h.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (h.comp measurable_snd)) |>.mpr
        (ae_of_all _ fun _ => rfl)
  filter_upwards [ae_of_ae_map h.aemeasurable (Measure.ae_ae_of_ae_compProd he)] with σ hσ
  exact hσ.mono fun τ he i hi => congrFun he ⟨i,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy
end
