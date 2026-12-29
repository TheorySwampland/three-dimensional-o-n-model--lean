module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Bound
import Mathlib.Tactic.Linarith

/-! Keep the truncation fixed while replacing a local plane sample by
a finite digit observable with precisely the same spatial support bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Loop.Time
open Equator.Plane (place mem_block)
open Equator.Contact.Outer.Entry (seen_eq_information)
open Equator.Contact.Outer.Entry.Reveal (seen seen_le)
open Recovery.Plane
open Recovery.Plane.Hole (Reading)
open Light.Plane (samplePoint)
open NonGaussian.Charge.Truncation (clip continuous_clip abs_clip abs_sub_clip_le)

def box (c x : ℝ) := clip c x / c

theorem box_bound {c : ℝ} (hc : 0 < c) (x : ℝ) : |box c x| ≤ 1 := by
  rw [box,abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
  exact abs_clip hc.le x

theorem box_continuous (c : ℝ) : Continuous (box c) := (continuous_clip c).div_const c

theorem box_cost {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {X Y : Ξ → ℝ}
    {c δ : ℝ} (hc : 0 < c) (hi : Integrable (fun ξ => (Y ξ - X ξ)^2) ρ)
    (h : (∫ ξ, (Y ξ - X ξ)^2 ∂ρ) ≤ δ*c^2) :
    (∫ ξ, (box c (Y ξ) - box c (X ξ))^2 ∂ρ) ≤ δ := by
  calc
    _ ≤ ∫ ξ, (Y ξ - X ξ)^2 / c^2 ∂ρ := by
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.div_const _) ?_
      refine .of_forall fun ξ => ?_
      change (box c (Y ξ) - box c (X ξ))^2 ≤ (Y ξ - X ξ)^2 / c^2
      simp only [box,← sub_div,div_pow]
      exact div_le_div_of_nonneg_right (sq_le_sq.mpr (abs_sub_clip_le _ _ _)) (sq_nonneg _)
    _ ≤ δ := by rw [integral_div,div_le_iff₀ (sq_pos_of_pos hc)]; exact h

theorem fitted_digit {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {π : Ξ → SpinConfiguration 2}
    (hπ : MeasurePreserving π ρ ν.toMeasure)
    {X : Ξ → ℝ} (hX : Measurable X) {Y : SpinConfiguration 2 → ℝ} (hY : Measurable Y)
    {t : ℕ → ℝ} {D : Set ℂ} {n : ℕ} {A : Finset Sweep.Site}
    (hs : ∀ x ∈ A, samplePoint t n x ∈ D)
    (ha : DependsOn Y (place '' (A : Set Sweep.Site)))
    {ε c : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hi : Integrable (fun ξ => (Y (π ξ) - X ξ)^2) ρ)
    (he : (∫ ξ, (Y (π ξ) - X ξ)^2 ∂ρ) ≤ ε/9*c^2) :
    ∃ b : Reading, Fits t D n b ∧
      (∫ ξ, (b.value (π ξ) - box c (X ξ))^2 ∂ρ) ≤ ε := by
  let Z := box c ∘ Y
  have hm : Measurable Z := (box_continuous c).measurable.comp hY
  have hb : ∀ σ, |Z σ| ≤ 1 := fun _ => box_bound hc _
  have hZ : MemLp Z 2 ν.toMeasure := MemLp.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hb σ))
  have hseen : Measurable[seen A] Z := by
    rw [seen_eq_information]
    exact Recovery.Cell.measurable_local hm fun _ _ h => congrArg (box c) (ha h)
  have hcond : ν.toMeasure[Z | seen A] = Z :=
    condExp_of_stronglyMeasurable (seen_le A) hseen.stronglyMeasurable
      (hZ.integrable (by norm_num))
  obtain ⟨b,k,hk,hr⟩ := Embedding.Local.approximate ν hm hb A (show 0 < ε/9 by positivity)
  rw [hcond] at hr
  refine ⟨b,fun x hx => hs x.1 (mem_block.mp (hk ▸ hx)).1,?_⟩
  have hM : MemLp b.value 2 ν.toMeasure :=
    MemLp.of_bound (measurable_value b).aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (value_bound b σ))
  have hW : MemLp (box c ∘ X) 2 ρ :=
    MemLp.of_bound ((box_continuous c).measurable.comp hX).aestronglyMeasurable 1
      (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le (box_bound hc _))
  have h₁ := (Embedding.Local.sample_gap hπ (measurable_value b) hm).trans_lt hr
  have h₂ := box_cost (Y := Y ∘ π) hc hi he
  refine (Recovery.Strong.Coupling.chain (hM.comp_measurePreserving hπ)
    (hZ.comp_measurePreserving hπ) hW hW).trans ?_
  simp only [Z,Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0),integral_zero] at h₁ h₂ ⊢
  linarith only [h₁,h₂,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
