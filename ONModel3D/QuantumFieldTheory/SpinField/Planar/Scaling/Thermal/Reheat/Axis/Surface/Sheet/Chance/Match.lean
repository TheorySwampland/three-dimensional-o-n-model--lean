module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Chance.Known

/-! The true marginal density of a thermal cube agrees with the
density read in any containing interior window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Equator Equator.Window
open Equator.Prior.Volume (Weight Config integrable)
open Equator.Prior.Sheet (Reading_unique)
open Volume (cube cube_fits)
open Window.Ramp.White (Sample labels)
open Window.Ramp.Budget.Centered (Reading Reads odds)
open Detect.Window.Ramp.Budget.Centered (reading logDensity)
open scoped ENNReal

variable (β : ℝ) {n : ℕ} {K : Finset Site} {X : ℝ}

theorem dens_reading (hK : K ⊆ box n) (X : ℝ) :
    Reading (sample β n) X (labels K ∅) (fun p => Real.log ((cube β n).dens K p.1)) := by
  have hm := (continuous_read (N := 2) K).measurable
  have hs := Window.Ramp.White.spin_law X (sample β n)
  refine ⟨((cube β n).continuous_log K).measurable.comp measurable_fst,
    Window.Ramp.White.on_iff.mp fun x y ht _ =>
      congrArg Real.log ((cube β n).dens_depends K fun i hi => ht i hi),
    hs.integrable_comp_of_integrable (integrable ((cube β n).continuous_log K) _),?_⟩
  intro t ht hu
  let σ : Config := PhaseDiagram.XY.aligned
  let sectionMap := fun η : Pattern 2 K => (fillRegion K σ η,(0 : Window.Ramp.White.Tag → Window.Ramp.Channel.Vector))
  let s := t ∘ sectionMap
  have hms : Measurable s := ht.comp ((continuous_fill K σ).measurable.prodMk measurable_const)
  have he (p : Sample) : t p = s (read K p.1) := by
    apply hu
    intro i hi
    have hi' : i ∈ Window.Ramp.truth K := by simpa [labels] using hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    simp [Window.Ramp.White.same,sectionMap,fillRegion,hx]
    rfl
  have hd (p : Sample) : odds (Real.log ((cube β n).dens K p.1)) =
      ENNReal.ofReal ((cube β n).table K (read K p.1)) := by
    rw [odds,Real.exp_log ((cube β n).dens_pos K _),Weight.table_read]
  have hw : Measurable fun η => ENNReal.ofReal ((cube β n).table K η) :=
    ((cube β n).continuous_table K).measurable.ennreal_ofReal
  simp only [he,hd]
  calc
    _ = ∫⁻ τ, s (read K τ) ∂(sample β n).toMeasure :=
      hs.lintegral_comp (hms.comp hm)
    _ = ∫⁻ η, s η ∂((sample β n).toMeasure.map (read K)) := (lintegral_map hms hm).symm
    _ = ∫⁻ η, ENNReal.ofReal ((cube β n).table K η) * s η ∂reference 2 K := by
      rw [(cube_fits β hK).marginal]
      exact lintegral_withDensity_eq_lintegral_mul _ hw hms
    _ = ∫⁻ η, s η * ENNReal.ofReal ((cube β n).table K η) ∂reference 2 K :=
      lintegral_congr fun η => mul_comm _ _
    _ = _ := ((Window.Ramp.White.base_read K).lintegral_comp (hms.mul hw)).symm

/-- Agreement on one set inside a window. -/
theorem dens_match {U : Finset Site} (hU : ResamplesWindow β U (sample β n)) (hK : K ⊆ U)
    (hn : U ⊆ box n) (X : ℝ) : ∀ᵐ p ∂Window.Ramp.White.law (sample β n) X,
      logDensity β (sample β n) X U K ∅ p = Real.log ((cube β n).dens K p.1) :=
  Reading_unique (reading X hU hK (by simp)) (dens_reading β (hK.trans hn) X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
