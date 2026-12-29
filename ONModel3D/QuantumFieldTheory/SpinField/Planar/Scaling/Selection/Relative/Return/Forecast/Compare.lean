module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Report

/-! The product of the two forecasts under the full white record
has the same integral as the product on the finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Window
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Magnetic (Sample On)
open Equator.Window.Bridge.Relative (forecast measurable_forecast forecast_on)
open Equator.Window.Ramp.Shell.Fisher (replaceState measurable_replaceState sample_integral)
open Stress.Fixed.Construction.Posterior.Precision (abs_mean)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Q : Finset Site} {D : Finset White.Tag}
    {f g : Ramp.Channel.Field → ℝ} {m : Sample → ℝ}

local notation "μ" => Magnetic.law ν X ∅
local notation "readout" => forecast ν X U J D ∅

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Window.Bridge (Layout UsesPins)
open Equator.Window.Bridge.Channel (Data)

variable {Λ : Finset Site} {K : Type} [Fintype K] {A : Bridge.Channel ↥Λ K}
    (l : Layout A X D) (σ₀ : SpinConfiguration 2)

local notation "G" => freeGraph betaChi_pos.le Λ
local notation "T" => observedSites Λ J
local notation "vol" => volumeLaw betaChi Λ 0 σ₀
local notation "π" => Magnetic.law vol X ∅
local notation "θ" => White.law vol X

local notation "M" => forecast vol X U J D ∅

include l

theorem simultaneous (hν : ResamplesWindow betaChi U vol) (hu : U ⊆ Λ)
    (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) (hl : DependsOn f (U : Set Site))
    (hg : Continuous g) (hg' : ∀ x, |g x| ≤ 1) (hr : DependsOn g (U : Set Site)) :
    (∫ p, M f p * M g p ∂π) =
      ∫ p, A.value G T (localize Λ f) p * A.value G T (localize Λ g) p
        ∂(A.joint G T).toMeasure := by
  let a := M f
  let b (p : Sample) := side l J g p.1
  have ha : Bounded a := bounded _ _ _ _ _ hf.measurable hb
  have hoa : On J D ∅ a := forecast_on vol X J hd (by simp) hf.measurable hl
  have hca (p : Sample) : Continuous fun σ => a ((σ,p.1.2),p.2) :=
    Magnetic.continuous_state_mean vol X U J D ∅ p hf
  have hbc : Bounded b := (side_bounded l J hg hg').comp measurable_fst
  have hob : On J D ∅ b := fun p q hs hw _ => side_on l J g p.1 q.1 hs hw
  have hcb (p : Sample) : Continuous fun σ => b ((σ,p.1.2),p.2) := by
    let y := (l.project p.1).2
    have hu' : Continuous fun σ : Ramp.Channel.Field =>
        ((fun i : ↥Λ => σ i.val),y) :=
      (continuous_pi fun i => continuous_apply i.val).prodMk continuous_const
    exact (A.forecast_cont G T (localize_cont Λ hg)).comp hu'
  have h₁ := project (X := X) hν hj hd hg.measurable hr hg' ha hoa
  have h₂ := test_sample l σ₀ (hj.trans hu) hg hg' (hr.mono (coe_subset.mpr hu)) ha hoa hca
  have h₃ := project (X := X) hν hj hd hf.measurable hl hb hbc hob
  have h₄ := test_sample l σ₀ (hj.trans hu) hf hb (hl.mono (coe_subset.mpr hu)) hbc hob hcb
  have hh : (∫ p, a p * b p ∂π) = ∫ p, b p * a p ∂π := by simp_rw [mul_comm (a _) (b _)]
  have hh' : (∫ p, b p * side l J f p.1 ∂π) = ∫ p, side l J f p.1 * side l J g p.1 ∂π := by
    simp_rw [b,mul_comm (side l J g _) (side l J f _)]
  exact h₁.symm.trans (h₂.trans (hh.trans
    (h₃.symm.trans (h₄.trans (hh'.trans (both_sides l σ₀ hf hg))))))

theorem compare (hν : ResamplesWindow betaChi U vol) (hu : U ⊆ Λ)
    (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) (hl : DependsOn f (U : Set Site))
    (hg : Continuous g) (hg' : ∀ x, |g x| ≤ 1) (hr : DependsOn g (U : Set Site)) :
    Flow.energy A G T (localize Λ f) (localize Λ g) =
      (∫ p, f p.1.1 * g p.1.1 ∂π) - (∫ p, M f p * M g p ∂π) := by
  have hm (x : Ramp.Channel.Field) : |f x * g x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg' x)).trans (hb x)
  have ha : DependsOn (fun x => f x * g x) (Λ : Set Site) := by
    intro σ τ he
    exact congrArg₂ (· * ·) ((hl.mono (coe_subset.mpr hu)) he)
      ((hr.mono (coe_subset.mpr hu)) he)
  rw [Flow.energy_eq _ _ _ (localize_cont Λ hf) (localize_cont Λ hg)
    (fun _ => hb _) (fun _ => hg' _),simultaneous l σ₀ hν hu hj hd hf hb hl hg hg' hr,
    direct l σ₀ (hj.trans hu) (hf.fun_mul hg) hm ha,
    Flow.mean_value A G T (localize_cont Λ (hf.fun_mul hg)) (fun _ => hm _)]
  rfl

theorem square (hν : ResamplesWindow betaChi U vol) (hu : U ⊆ Λ)
    (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) (hl : DependsOn f (U : Set Site)) :
    A.estimate G T (localize Λ f) 2 = ∫ p, M f p ^ 2 ∂π := by
  simpa only [Bridge.Channel.estimate,sq] using
    (simultaneous l σ₀ hν hu hj hd hf hb hl hf hb hl).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
