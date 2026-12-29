module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Stripe
import Mathlib.Tactic.Linarith

/-! Select the prediction threshold after the polynomial cost and
the sampling exponents, uniformly over every eligible thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open StatisticalMechanics.PhaseDiagram

def Trials (p : ℕ) (α : ℝ) : Prop :=
  ∀ b : ℕ, ∀ᶠ N : ℝ in atTop, ∀ (β : Length.Band) (r i : ℕ),
    (r:ℝ) * m β ≤ 1 → Ramp.ratio r i = N → N ^ (4*p) ≤ r →
    ∀ g : Ramp.Gap 0 r ∅, g.Q ⊆ Ramp.ball 0 r 2 → ((N^α)⁻¹)^8 ≤ g.width →
      Bridge.Tested β g N (N^p) ((N^α)⁻¹) b

theorem Trials.rate {p : ℕ} {α : ℝ} (h : Trials p α) (ht : Current.BoundedTwist)
    (hp : 2 ≤ p) (hα : 0 < α) (hα' : α ≤ 1) (h₁ : 1 ≤ α*p) :
    ∃ d : Ramp.Rate, 1 ≤ d.α*d.p ∧ 1000 * (1 + |betaChi|) ≤ d.C ∧
      ∀ (β : Length.Band) (r : ℕ), (r:ℝ) * m β ≤ 1 → Checks (XY.freeState β) d r := by
  obtain ⟨b,hb⟩ := Bridge.stripe ht (96*p) (by omega)
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((h b).and (hb.and (eventually_ge_atTop 1)))
  obtain ⟨D,hD,hD',he⟩ := ((eventually_ge_atTop H).and
    ((eventually_ge_atTop ((8:ℝ)^p)).and
    ((tendsto_rpow_atTop hα).eventually_ge_atTop 4))).exists
  let C := 1000 * (1 + |betaChi|)
  have hC : 1 ≤ C := by unfold C; linarith only [abs_nonneg betaChi]
  refine ⟨⟨p,α,C,D,hp,hα,hα',hC,hD',he⟩,h₁,le_rfl,?_⟩
  intro β r hm i N hn hri
  obtain ⟨hg,hs,hn'⟩ := hH N (hD.trans hn)
  have hu : N⁻¹ ≤ (N^α)⁻¹ := by
    have hn₀ := zero_lt_one.trans_le hn'
    exact (inv_le_inv₀ hn₀ (by positivity)).mpr
      ((Real.rpow_le_rpow_of_exponent_le hn' hα').trans_eq (Real.rpow_one _))
  have hu' : (N^α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hn' hα.le)
  exact hs β r hm (N^p) (N^α)⁻¹ hu hu' (hg β r i hm rfl hri)

variable {S : LatticeFamily} {P : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}

theorem Trials.step {p : ℕ} {α : ℝ} (h : Trials p α) (ht : Current.BoundedTwist)
    (hp : 2 ≤ p) (hα : 0 < α) (hα' : α ≤ 1) (h₁ : 1 ≤ α*p)
    (hs : Reheat.Realization S b a z P) :
    Step (fun i => XY.freeState (b i)) a := by
  obtain ⟨d,hd,hc,he⟩ := h.rate ht hp hα hα' h₁
  refine White.step hd hc ?_
  filter_upwards [hs.mass.eventually_le_const (show 0 < (8:ℝ)⁻¹ by norm_num),
    Tendsto.eventually_le_const zero_lt_one hs.fine] with i hm ha
  refine he _ _ ?_
  change (a i).val⁻¹ * m (b i) ≤ (8:ℝ)⁻¹ at hm
  have hr : (radius (a i):ℝ) ≤ 8 * (a i).val⁻¹ := by
    unfold radius
    push_cast
    have h₁ := (one_le_inv₀ (a i).property).mpr ha
    linarith only [h₁,Nat.ceil_lt_add_one (inv_nonneg.mpr (a i).property.le)]
  have hu := mul_le_mul_of_nonneg_right hr (m_nonneg (Length.in_band (b i).property))
  linarith only [hm,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
