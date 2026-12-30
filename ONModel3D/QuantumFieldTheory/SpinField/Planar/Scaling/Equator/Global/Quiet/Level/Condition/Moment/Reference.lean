module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Scale

/-! The local information variable of a translated free box agrees
with the gain of its noiseless table. The table estimate therefore
bounds the positive moment of the gain in any translated box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment

open MeasureTheory Finset StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config Weight haar integrable reference_eq)
open Equator.Prior.Sheet (Tame Reading_unique blank blank_tags)
open Equator.Window
open Equator.Window.Ramp
open White (Sample labels)
open Budget.Centered (Reading reading logDensity odds increment)
open Turn (tilted)
open scoped ENNReal

variable {D K U J P S : Finset Site} {X C δ : ℝ} {w : Weight} {ν : Channel.State}

abbrev free (D : Finset Site) := tilted (0 : ↥D → ℝ)

theorem free_fits (σ : Config) (h : K ⊆ D) : (free D).Fits (volumeLaw betaChi D 0 σ) K := by
  intro E hE
  have hf := (continuous_fill D σ).measurable
  have hs := (continuous_read (N := 2) K).measurable
  have hb := (continuous_read (N := 2) D).measurable
  have hm := hf (hs hE)
  let Z := ∫ η, weight betaChi D 0 η ∂reference 2 D
  have hw := (continuous_weight (N := 2) betaChi D 0).div_const Z
  have hq (η : Pattern 2 D) : 0 < weight betaChi D 0 η / Z :=
    div_pos (Real.exp_pos _) (partition_pos betaChi D 0)
  have hp : read (N := 2) D ⁻¹' (fillRegion D σ ⁻¹' (read K ⁻¹' E)) = read K ⁻¹' E := by
    ext τ
    have he : read K (fillRegion D σ (read D τ)) = read K τ :=
      funext fun i => dite_eq_left (h i.property)
    change read K (fillRegion D σ (read D τ)) ∈ E ↔ _
    rw [he]
    rfl
  rw [volumeLaw,ProbabilityMeasure.toMeasure_map,measureReal_def,Measure.map_apply hf (hs hE)]
  change ((reference 2 D).withDensity (fun η => ENNReal.ofReal (weight betaChi D 0 η / Z)) _).toReal = _
  rw [withDensity_apply _ hm,← ofReal_integral_eq_lintegral_ofReal
    ((hw.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn)
    (.of_forall fun η => (hq η).le),ENNReal.toReal_ofReal (integral_nonneg fun η => (hq η).le),
    ← reference_eq,setIntegral_map hm hw.aestronglyMeasurable hb.aemeasurable,hp]
  have hz (η : Pattern 2 D) : Real.exp (Current.Twist.action D 0 η) = weight betaChi D 0 η := by
    simp [Current.Twist.weight_action,LeeYang.projection]
  simp only [free,tilted,LeeYang.partition,hz]
  rfl

theorem dens_reading (hf : w.Fits ν K) (X : ℝ) :
    Reading ν X (labels K ∅) (fun p => Real.log (w.dens K p.1)) := by
  have hm := (continuous_read (N := 2) K).measurable
  have hs := Window.Ramp.White.spin_law X ν
  refine ⟨(w.continuous_log K).measurable.comp measurable_fst,
    Window.Ramp.White.on_iff.mp fun x y ht _ =>
      congrArg Real.log (w.dens_depends K fun i hi => ht i hi),
    hs.integrable_comp_of_integrable (integrable (w.continuous_log K) _),?_⟩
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
  have hd (p : Sample) : odds (Real.log (w.dens K p.1)) =
      ENNReal.ofReal (w.table K (read K p.1)) := by
    rw [odds,Real.exp_log (w.dens_pos K _),Weight.table_read]
  have hw : Measurable fun η => ENNReal.ofReal (w.table K η) :=
    (w.continuous_table K).measurable.ennreal_ofReal
  simp only [he,hd]
  calc
    _ = ∫⁻ τ, s (read K τ) ∂ν.toMeasure :=
      hs.lintegral_comp (hms.comp hm)
    _ = ∫⁻ η, s η ∂(ν.toMeasure.map (read K)) := (lintegral_map hms hm).symm
    _ = ∫⁻ η, ENNReal.ofReal (w.table K η) * s η ∂reference 2 K := by
      rw [hf.marginal]
      exact lintegral_withDensity_eq_lintegral_mul _ hw hms
    _ = ∫⁻ η, s η * ENNReal.ofReal (w.table K η) ∂reference 2 K :=
      lintegral_congr fun η => mul_comm _ _
    _ = _ := ((Window.Ramp.White.base_read K).lintegral_comp (hms.mul hw)).symm

theorem gain_tame (hν : ResamplesWindow betaChi U ν) (hw : ∀ K ⊆ U, w.Fits ν K)
    (hj : J ⊆ U) (hp : P ⊆ U) (hs : S ⊆ U)
    (h : Tame (White.law ν X) (increment ν X U J P S blank) C δ) :
    Tame ν.toMeasure (gain w J P S) C δ := by
  have he (K) (hK : K ⊆ U) : ∀ᵐ p ∂White.law ν X, logDensity ν X U K ∅ p =
      Real.log (w.dens K p.1) :=
    Reading_unique (reading X hν hK (by simp)) (dens_reading (hw _ hK) X)
  have hh := White.spin_law X ν
  have hi := integrable (gain_continuous w J P S) ν.toMeasure
  refine Tame.pull hh hi (h.dominate (hh.integrable_comp_of_integrable hi) ?_)
  filter_upwards [he _ (union_subset (union_subset hj hp) hs),he J hj,
    he _ (union_subset hj hp),he _ (union_subset hj hs)] with p h₁ h₂ h₃ h₄
  unfold increment
  rw [blank_tags]
  dsimp only
  rw [h₁,h₂,h₃,h₄]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment
end
