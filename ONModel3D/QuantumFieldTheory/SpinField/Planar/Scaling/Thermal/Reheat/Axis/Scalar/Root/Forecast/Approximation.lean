module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Iteration
import Mathlib.Tactic.Linarith

/-! Uniform approximation of a second-moment bounded inner reading
against every bounded exterior test. The approximants themselves
have a uniform ordinary second moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Scaling.Equator.Window
open Infrared Infrared.Moving
open NonGaussian
open Planar.Recovery (location)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Stress.Fixed.Gap.Report (Test)
open Finset

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {D ε η c C : ℝ} {X : ℕ → Ω → ℝ}

private theorem second {μ : ProbabilityMeasure Ω} {U f : Ω → ℝ}
    (hu : Continuous U) (hf : Continuous f) (hx : (∫ σ, U σ ^ 2 ∂μ.toMeasure) ≤ D^2)
    (hl : loss μ U f ≤ D^2) : (∫ σ, f σ ^ 2 ∂μ.toMeasure) ≤ (2*D)^2 := by
  have i₁ : Integrable (fun σ => U σ ^ 2) μ.toMeasure :=
    (hu.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have i₂ : Integrable (fun σ => (U σ - f σ)^2) μ.toMeasure :=
    ((hu.sub hf).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have i₃ : Integrable (fun σ => f σ ^ 2) μ.toMeasure :=
    (hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold loss at hl
  calc
    _ ≤ ∫ σ, 2*(U σ ^ 2 + (U σ - f σ)^2) ∂μ.toMeasure :=
      integral_mono i₃ ((i₁.add i₂).const_mul _) fun σ => by
        nlinarith only [sq_nonneg (2*U σ - f σ)]
    _ ≤ _ := by
      rw [integral_const_mul,integral_add i₁ i₂]
      linarith only [hx,hl]

variable (hS : IsRawField S) (h : Realization S b a z Q)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (R : ℕ → ℕ) (hD : 0 < D) (hε : 0 < ε) (hX : eligible b a X D)

include h hg hη hc hC hD hε hX in
theorem approximate :
    ∃ F : Finset Expansion, ∀ᶠ k in atTop, ∃ p ∈ F,
      let f := evaluate hS (a k) (z k) p
      let μ := XY.freeState (b k)
      DependsOn f (layer (a k) 2 : Set Site) ∧
      (∫ σ, f σ ^ 2 ∂μ.toMeasure) ≤ (2*D)^2 ∧
      accurate μ (Panel.outer a R k) (X k) f ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (D^2/(ε^2/4))
  have hneg := sub_neg.mpr ((div_lt_iff₀ (show 0 < ε^2/4 by positivity)).mp hn)
  obtain ⟨t,F,_,ht,hF⟩ := iterate hS h hg hη hc hC R hD hε hX n
  refine ⟨F,?_⟩
  filter_upwards [hX,hF] with k hx hk
  obtain ⟨p,hp,hs,hl,hor⟩ := hk
  refine ⟨p,hp,hs.mono (Finset.coe_subset.mpr (Ramp.ball_mono ht.le)),
    second hx.1 (evaluate hS (a k) (z k) p).continuous hx.2.2 hl,hor.resolve_right ?_⟩
  exact fun he => ((integral_nonneg fun σ => sq_nonneg _) : 0 ≤
    loss (XY.freeState (b k)) (X k) (evaluate hS (a k) (z k) p)).not_gt (he.trans_lt hneg)

include h hg hη hc hC hD hε hX in
theorem recurring :
    ∃ p : Expansion, ∃ᶠ k in atTop,
      let f := evaluate hS (a k) (z k) p
      let μ := XY.freeState (b k)
      (∫ σ, f σ ^ 2 ∂μ.toMeasure) ≤ (2*D)^2 ∧
      accurate μ (Panel.outer a R k) (X k) f ε := by
  obtain ⟨F,hF⟩ := approximate hS h hg hη hc hC R hD hε hX
  obtain ⟨p,_,hp⟩ := F.frequently_exists.mp hF.frequently
  exact ⟨p,hp.mono fun _ h => h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
