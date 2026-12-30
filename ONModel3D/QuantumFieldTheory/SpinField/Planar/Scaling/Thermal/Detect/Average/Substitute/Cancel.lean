module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tilt
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Increment
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Remove forecasts of rows with known input and identify the
information increment in the initial white experiment, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

variable {K : Finset White.Tag}

/-- Forecasts ignore those trial responses whose entire input
is already among the pinned angles. -/
theorem forecast_trial (ν : Channel.State) (X : ℝ) (U P : Finset Site)
    (D : Finset White.Tag) (ha : ∀ j ∈ A, j.2.1 ⊆ L) (p : Magnetic.Sample) :
    forecast β ν X U L P D A p = forecast β ν X U L P D ∅ p := by
  induction A using Finset.induction_on with
  | empty => rfl
  | @insert j A hj ih =>
    have hs := ha j (mem_insert_self ..)
    refine Eq.trans ?_ (ih (fun i hi => ha i (mem_insert_of_mem hi)))
    rw [forecast, forecast,
      Magnetic.density_magnetic ν X U D hj (hs.trans (subset_union_left (s₂ := P))),
      Magnetic.density_magnetic ν X U D hj hs,
      Real.log_mul (Magnetic.density_pos ..).ne' (Magnetic.channel_pos ..).ne',
      Real.log_mul (Magnetic.density_pos ..).ne' (Magnetic.channel_pos ..).ne', add_sub_add_right_eq_sub]

/-- The same cancellation applies to Gaussian rows with known input,
even when some other Gaussian rows remain in the prediction. -/
theorem forecast_white (ν : Channel.State) (X : ℝ) (U P : Finset Site)
    (A : Finset Magnetic.Tag) (hk : K ⊆ D) (hd : ∀ j ∈ D \ K, j.1 ∈ L) (p : Magnetic.Sample) :
    forecast β ν X U L P D A p = forecast β ν X U L P K A p := by
  have aux (V : Finset White.Tag) (hv : V ⊆ D \ K) :
      forecast β ν X U L P (K ∪ V) A p = forecast β ν X U L P K A p := by
    induction V using Finset.induction_on with
    | empty => rw [union_empty]
    | @insert j V hj ih =>
      have h := hv (mem_insert_self ..)
      have hs := hd j h
      have hn : j ∉ K ∪ V := notMem_union.mpr ⟨(mem_sdiff.mp h).2,hj⟩
      refine Eq.trans ?_ (ih ((subset_insert ..).trans hv))
      rw [union_insert, forecast, forecast,
        Magnetic.density_white ν X U A hn (mem_union_left P hs),
        Magnetic.density_white ν X U A hn hs,
        Real.log_mul (Magnetic.density_pos ..).ne' (Real.exp_ne_zero _),
        Real.log_mul (Magnetic.density_pos ..).ne' (Real.exp_ne_zero _),add_sub_add_right_eq_sub]
  simpa only [union_sdiff_of_subset hk] using aux (D \ K) (Subset.refl _)

theorem forecast_fresh (ν : Channel.State) (X : ℝ) (U P : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (h : J ⊆ L) (p : Magnetic.Sample) :
    forecast β ν X U L (P \ J) D A p = forecast β ν X U L P D A p := by
  have he : L ∪ P \ J = L ∪ P := by
    ext x
    simp only [mem_union, mem_sdiff]
    exact ⟨fun t => t.imp_right And.left, fun t => t.elim Or.inl fun hx =>
      (em (x ∈ J)).elim (fun hy => Or.inl (h hy)) (fun hy => Or.inr ⟨hx,hy⟩)⟩
  rw [forecast,he,forecast]

theorem centered_eq (ν : Channel.State) (X : ℝ) (U P : Finset Site)
    (Y : Panel) (hk : Bridge.tags Y ⊆ D) (hd : ∀ j ∈ D \ Bridge.tags Y, j.1 ∈ J ∪ W)
    (ha : ∀ j ∈ A, j.2.1 ⊆ J ∪ W) (p : Magnetic.Sample) :
    Centered.increment β ν X U J P W Y p.1 =
      forecast β ν X U (J ∪ W) (P \ J) D A p -
      forecast β ν X U J (P \ J) (Bridge.tags Y) ∅ p := by
  rw [forecast_fresh ν X U P D A subset_union_left, forecast_fresh ν X U P _ _ (Subset.refl _),
    forecast_trial ν X U P D ha, forecast_white ν X U P _ hk hd]
  simp only [Centered.increment, Centered.logDensity, forecast, Magnetic.density_empty,
    show J ∪ W ∪ P = J ∪ P ∪ W by ac_rfl]
  ring

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open LayerBridge.Surface (InRegion)
variable {η : Channel.State} {T : Finset Site} {f g : Channel.Field → ℝ}

open LayerBridge.Exterior (continuous_read)
variable {Q : Finset Site} {j : Magnetic.Tag}

theorem plain_reading (hη : LayerBridge.Surface.InRegion β U η) (hL : L ⊆ U)
    (ht : T ⊆ U \ L) (hn : neighborhood T \ T ⊆ L) (X : ℝ) (p : Magnetic.Sample)
    (hq : Q ⊆ T) :
    Magnetic.reading β η X U L ∅ ∅ p Q =
      (updateLaw β T p.1.1).toMeasure.map (LayerBridge.Exterior.read Q) := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [Magnetic.reading, integral_map_of_stronglyMeasurable (LayerBridge.Exterior.continuous_read Q).measurable
    F.continuous.stronglyMeasurable,
    integral_map_of_stronglyMeasurable (LayerBridge.Exterior.continuous_read Q).measurable
      F.continuous.stronglyMeasurable]
  apply plain_mean hη hL ht hn X p (F.continuous.comp (LayerBridge.Exterior.continuous_read Q))
  intro σ τ h
  exact congrArg F (funext fun x => h x.val (hq x.property))

theorem plain_density (hη : LayerBridge.Surface.InRegion β U η) (hL : L ⊆ U)
    (ht : T ⊆ U \ L) (hn : neighborhood T \ T ⊆ L) (X : ℝ) (p : Magnetic.Sample)
    (hq : Q ⊆ T) :
    Magnetic.nextDensity β η X U L ∅ ∅ p Q =
      windowDensity 2 Q (β, updateLaw β T p.1.1) := by
  have h := (Magnetic.reading_eq η X ∅ ∅ p (hq.trans ht)).symm.trans
    ((plain_reading hη hL ht hn X p hq).trans
      (marginal_eq_withDensity (LayerBridge.Exterior.updates_kernel β hq p.1.1).window))
  have hu := Magnetic.nextDensity_continuous (β := β) η X U L ∅ ∅ p Q
  have hv := (windowDensity 2 Q (β, updateLaw β T p.1.1)).continuous
  have he := (withDensity_eq_iff_of_sigmaFinite hu.measurable.ennreal_ofReal.aemeasurable
    hv.measurable.ennreal_ofReal.aemeasurable).mp h
  have : (reference 2 Q).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure fun _ : ↥Q => sphereLaw 2
  apply Measure.eq_of_ae_eq (μ := reference 2 Q) _ hu hv
  filter_upwards [he] with y hy
  simpa only [ENNReal.toReal_ofReal (Magnetic.nextDensity_pos ..).le,
    ENNReal.toReal_ofReal (windowDensity_pos ..).le] using congrArg ENNReal.toReal hy

theorem plain_prediction (hη : LayerBridge.Surface.InRegion β U η) (hL : L ⊆ U)
    (ht : T ⊆ U \ L) (hn : neighborhood T \ T ⊆ L) (X : ℝ) (p : Magnetic.Sample)
    (hj : j.2.1 ⊆ T) :
    Magnetic.prediction β η X U L ∅ ∅ p j =
      Relay.bare β T j.2.1 j.2.2 p.1.1 := by
  funext i
  unfold Magnetic.prediction Relay.bare
  apply plain_mean hη hL ht hn X p
    ((Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2))
  intro σ τ h
  dsimp only [Function.comp_apply]
  rw [Relay.reading_congr (F := j.2.1) (σ := σ) (τ := τ) (fun _ hx => h _ (hj hx))]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
