module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Annulus

/-! A white panel in the outer part of the annulus still predicts the
wider inner record, with a common finite menu of magnetic readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling.Equator.Window Infrared Infrared.Moving
open Forecast (layer outer_layer)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {η c C : ℝ}

theorem forecast_measured (h : Realization S b a z Q) (hg : Growth η c C) (R : ℕ → ℕ) :
    Panel.Measured (fun k => XY.freeState (b k)) a
      (fun k => layer (a k) (3/2)) (Panel.outer a R) := by
  have ha := NonGaussian.Ratio.tendsto_atBot_of_vanishing h.fine
  refine (Panel.noisy_of_both ha ?_).measured (Panel.mass_bound h hg)
  intro d hd
  obtain ⟨rate,hrate⟩ := Panel.White.thermal_step h
  obtain ⟨M,hM,hm⟩ := Forecast.fixed (w := 1/2) rate hd
  refine ⟨M,hM,?_⟩
  filter_upwards [hrate,(Screen.grow ha).eventually hm,
    Tendsto.eventually_le_const (show (0:ℝ) < 1/2 by norm_num) h.fine] with k hk hf hsmall
  let g : Ramp.Gap 0 (Panel.radius (a k)) ∅ :=
    ⟨3/2,2,by norm_num,by norm_num,le_rfl,layer (a k) (3/2),Panel.outer a R k,
      Finset.Subset.refl _,Finset.sdiff_disjoint.mono_right (outer_layer hsmall),
      Finset.disjoint_empty_right _,Finset.disjoint_empty_right _⟩
  obtain ⟨Y,hy,hb⟩ := hf (XY.freeState (b k)) hk.1 hk.2 g (by norm_num [g,Ramp.Gap.width])
  have he : g.band ⊆ Panel.band (a k) := by
    change layer (a k) 2 \ layer (a k) (3/2) ⊆ Panel.band (a k)
    have h₁ : box (Panel.radius (a k)) ⊆ layer (a k) (3/2) := by
      rw [← Screen.lower]
      exact Ramp.ball_mono (by norm_num)
    have h₂ : layer (a k) 2 = box (2 * Panel.radius (a k)) := Screen.upper _
    rw [h₂]
    intro x hx
    obtain ⟨hu,hl⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hu,fun hx => hl (h₁ hx)⟩
  exact ⟨Y,⟨hy.1.trans he,hy.2⟩,hb⟩

theorem forecast_menu (hS : IsRawField S) (h : Realization S b a z Q)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (R : ℕ → ℕ)
    {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, ∃ X : Fin N → Cell annulus, ∀ᶠ k in atTop,
      let W := fun j => ⇑(Infrared.Moving.sample hS (a k) (z k) (X j).row)
      Panel.Predicts (XY.freeState (b k)) W (Panel.outer a R k) (layer (a k) (3/2)) d := by
  obtain ⟨N,X,hX⟩ := Infrared.Moving.forecast hS h hg hη hc hC (forecast_measured h hg R) hd
  exact ⟨N,X,hX.mono fun _ hk => hk.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
