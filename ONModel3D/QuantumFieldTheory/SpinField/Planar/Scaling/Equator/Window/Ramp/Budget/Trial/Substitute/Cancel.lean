module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tilt
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Increment
import Mathlib.Tactic.Ring

/-! Remove forecasts of rows with known input and identify the
information increment in the initial white experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}


open Magnetic (density density_white density_magnetic density_pos)

variable {K : Finset White.Tag}

/-- Forecasts ignore those trial responses whose entire input
is already among the pinned angles. -/
theorem forecast_trial (ν : Channel.State) (X : ℝ) (U P : Finset Site)
    (D : Finset White.Tag) (ha : ∀ j ∈ A, j.2.1 ⊆ L) (p : Sample) :
    forecast ν X U L P D A p = forecast ν X U L P D ∅ p := by
  induction A using Finset.induction_on with
  | empty => rfl
  | @insert j A hj ih =>
    have hs := ha j (mem_insert_self ..)
    refine Eq.trans ?_ (ih (fun i hi => ha i (mem_insert_of_mem hi)))
    rw [forecast, forecast,
      density_magnetic ν X U D hj (hs.trans (subset_union_left (s₂ := P))),
      density_magnetic ν X U D hj hs,
      Real.log_mul (density_pos ..).ne' (Magnetic.channel_pos ..).ne',
      Real.log_mul (density_pos ..).ne' (Magnetic.channel_pos ..).ne', add_sub_add_right_eq_sub]

/-- The same cancellation applies to Gaussian rows with known input,
even when some other Gaussian rows remain in the prediction. -/
theorem forecast_white (ν : Channel.State) (X : ℝ) (U P : Finset Site)
    (A : Finset Tag) (hk : K ⊆ D) (hd : ∀ j ∈ D \ K, j.1 ∈ L) (p : Sample) :
    forecast ν X U L P D A p = forecast ν X U L P K A p := by
  have aux (V : Finset White.Tag) (hv : V ⊆ D \ K) :
      forecast ν X U L P (K ∪ V) A p = forecast ν X U L P K A p := by
    induction V using Finset.induction_on with
    | empty => rw [union_empty]
    | @insert j V hj ih =>
      have h := hv (mem_insert_self ..)
      have hs := hd j h
      have hn : j ∉ K ∪ V := notMem_union.mpr ⟨(mem_sdiff.mp h).2,hj⟩
      refine Eq.trans ?_ (ih ((subset_insert ..).trans hv))
      rw [union_insert, forecast, forecast,
        density_white ν X U A hn (mem_union_left P hs),
        density_white ν X U A hn hs,
        Real.log_mul (density_pos ..).ne' (Real.exp_ne_zero _),
        Real.log_mul (density_pos ..).ne' (Real.exp_ne_zero _),add_sub_add_right_eq_sub]
  simpa only [union_sdiff_of_subset hk] using aux (D \ K) (Subset.refl _)

theorem forecast_fresh (ν : Channel.State) (X : ℝ) (U P : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (h : J ⊆ L) (p : Sample) :
    forecast ν X U L (P \ J) D A p = forecast ν X U L P D A p := by
  have he : L ∪ P \ J = L ∪ P := by
    ext x
    simp only [mem_union, mem_sdiff]
    exact ⟨fun t => t.imp_right And.left, fun t => t.elim Or.inl fun hx =>
      (em (x ∈ J)).elim (fun hy => Or.inl (h hy)) (fun hy => Or.inr ⟨hx,hy⟩)⟩
  rw [forecast,he,forecast]

theorem centered_eq (ν : Channel.State) (X : ℝ) (U P : Finset Site)
    (Y : Panel) (hk : Bridge.tags Y ⊆ D) (hd : ∀ j ∈ D \ Bridge.tags Y, j.1 ∈ J ∪ W)
    (ha : ∀ j ∈ A, j.2.1 ⊆ J ∪ W) (p : Sample) :
    Centered.increment ν X U J P W Y p.1 =
      forecast ν X U (J ∪ W) (P \ J) D A p -
      forecast ν X U J (P \ J) (Bridge.tags Y) ∅ p := by
  rw [forecast_fresh ν X U P D A subset_union_left, forecast_fresh ν X U P _ _ (Subset.refl _),
    forecast_trial ν X U P D ha, forecast_white ν X U P _ hk hd]
  simp only [Centered.increment, Centered.logDensity, forecast, Magnetic.density_empty,
    show J ∪ W ∪ P = J ∪ P ∪ W by ac_rfl]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
