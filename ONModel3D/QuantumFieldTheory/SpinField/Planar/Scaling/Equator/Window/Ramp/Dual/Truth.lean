module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Fresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Variational
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
import Mathlib.Tactic.FunProp

/-! The exact coordinates of the joint table have their original
Gibbs entropies. Only a finite-window density is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual

open LayerBridge.Exterior (read continuous_read)

variable {ν : Channel.State} {U : Finset Site} (X : ℝ)

theorem spin_law (ν : Channel.State) : MeasurePreserving Prod.fst (law ν X) ν.toMeasure := by
  refine ⟨measurable_fst, ?_⟩
  rw [law, Measure.map_map measurable_fst (measurable_record X)]
  exact measurePreserving_fst.map_eq

theorem spin_integral (ν : Channel.State) {f : Channel.Field → ℝ} (hf : Measurable f) :
    (∫ p, f p.1 ∂law ν X) = ∫ σ, f σ ∂ν.toMeasure := by
  have h := spin_law X ν
  exact (integral_map (μ := law ν X) measurable_fst.aemeasurable
    hf.aestronglyMeasurable).symm.trans (by rw [h.map_eq])

theorem base_read (U : Finset Site) :
    MeasurePreserving (fun p : Sample => read U p.1) base (reference 2 U) := by
  have h : MeasurePreserving (read (N := 2) U) spins (reference 2 U) :=
    ⟨(continuous_read U).measurable, Measure.infinitePi_map_restrict (fun _ : Site => sphereLaw 2)⟩
  exact h.comp measurePreserving_fst

theorem base_integral {f : Pattern 2 U → ℝ} (hf : Measurable f) :
    (∫ p : Sample, f (read U p.1) ∂base) = ∫ η, f η ∂reference 2 U :=
  (integral_map (base_read U).measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [(base_read U).map_eq])

theorem truth_factor {g : Sample → ℝ} (hg : Measurable g) (hu : Uses same (truth U) g) :
    ∃ f : Pattern 2 U → ℝ, Measurable f ∧ g = fun p => f (read U p.1) := by
  obtain ⟨σ, _⟩ := (ae_of_all spins (fun _ => True.intro)).exists
  let sectionMap := fun η : Pattern 2 U => (fillRegion U σ η, (0 : Tag → Channel.Vector))
  refine ⟨g ∘ sectionMap, hg.comp ((continuous_fill U σ).measurable.prodMk measurable_const), ?_⟩
  funext p
  apply hu
  intro k hk
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  simp [same, sectionMap, fillRegion, hi, LayerBridge.Exterior.read]

def trueLog (ν : Channel.State) (U : Finset Site) (p : Sample) :=
  Real.log (Budget.actual ν U p.1)

theorem truth_density (hν : IsFreeBoundaryState betaChi ν) (U : Finset Site) :
    Dual.Density same base (law ν X) (truth U) (trueLog ν U) where
  meas := ((Budget.continuous_actual ν U).measurable.comp measurable_fst).log
  use := by
    intro x y he
    have hm : read U x.1 = read U y.1 :=
      funext fun i => he (Sum.inl i.val) ((mem_truth _ _).mpr i.property)
    unfold trueLog Budget.actual
    rw [hm]
  finite := (spin_law X ν).integrable_comp_of_integrable (Budget.log_integrable ν U)
  formula g hg hu := by
    obtain ⟨f, hf, rfl⟩ := truth_factor hg hu
    have hs : Measurable (fun σ : Channel.Field => f (read U σ)) :=
      hf.comp (continuous_read U).measurable
    have hm : Measurable (fun η => f η * windowDensity 2 U (betaChi, ν) η) :=
      hf.mul (windowDensity 2 U _).continuous.measurable
    simp only [trueLog, Real.exp_log (Budget.positive _ _ _)]
    exact (spin_integral X ν hs).trans
      ((integral_window (resamplesWindow_of_gibbs (free_isGibbs hν) U) hf).trans
        (base_integral hm).symm)

theorem truth_value (hν : IsFreeBoundaryState betaChi ν) (U : Finset Site) :
    cost same base (law ν X) (truth U) = -Layer.marginalEntropy ν U := by
  rw [(truth_density X hν U).compute, Layer.marginalEntropy, neg_neg]
  exact spin_integral X ν (Budget.continuous_actual ν U).measurable.log

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White
end
