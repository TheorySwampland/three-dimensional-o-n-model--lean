module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two samples with the same letters which also agree on some known
cells near the center. Drawing the unknown cells again gives almost the
same mean of a central reading, whatever the two samples are outside. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Carrier
open Stress.Fixed.Construction (Animal.Rooted)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Probe
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor Word)
open Block (tile region index)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L N : ℕ} {P : Sensor A c L} {y : Word A N}
    {U O K T : Finset Site}

theorem pair_compare {k : ℕ} (hg : Guard U O K k) (hK : K ⊆ T) {W : Ω → ℝ} {B : ℝ}
    (hW : Test W B) (hp : ∀ z, 0 ≤ W z)
    (hc : ∀ o ∈ O, ∀ S : Finset Site, S.card ≤ k → Animal.Rooted o S →
      ∀ z, Real.exp (2 * ∑ i ∈ S, if i ∈ U then P.localError i y z else 0) ≤ W z)
    {f : Ω → ℝ} (hf : Test f 1) (hl : DependsOn f (region c L K : Set Site)) {σ τ : Ω}
    (hs : ∀ i, index c L i ∈ U → index c L i ∉ T → τ i = σ i) :
    |(∫ ξ, f ξ ∂(resample P y (U ∩ T) σ).toMeasure) -
        ∫ ξ, f ξ ∂(resample P y (U ∩ T) τ).toMeasure| ≤
      2 * Real.exp (-(decay*k)) * (O.card * Real.exp charge +
        (∫ ξ, W ξ ∂(resample P y (U ∩ T) σ).toMeasure) +
          ∫ ξ, W ξ ∂(resample P y (U ∩ T) τ).toMeasure) := by
  let X := P.world (U ∩ T) y
  let D := U \ T
  have hu : U \ D = U ∩ T := by
    ext i
    simp only [D,Finset.mem_sdiff,Finset.mem_inter,not_and_not_right]
    exact ⟨fun h => ⟨h.1,h.2 h.1⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩
  let o := overwrite c L D σ
  have ho : Overwrites X D o := overwrites c L X rfl D σ
  let Y := pinned X ho hu.le
  have hY (x : Ω) (g : Ω → ℝ) :
      Y.mean U x g = ∫ ξ, g ξ ∂(resample P y (U ∩ T) (o x)).toMeasure := by
    change (∫ ξ, g ξ ∂(X.law (U \ D) (o x)).toMeasure) = _
    rw [hu,world_law]
  have hD (u : Site) (h : u ∈ D) : u ∈ U ∧ u ∉ T := Finset.mem_sdiff.mp h
  have fixσ : o σ = σ := overwrite_eq fun i _ => rfl
  have fixτ : o τ = τ := overwrite_eq fun i hi => hs i (hD _ hi).1 (hD _ hi).2
  let w (z : Ω) := W (o z)
  have hw : Test w B := hW.comp ho.measurable
  have hcov : Covers Y O k w := by
    intro a ha S hS hr z
    refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ zero_le_two))
      (hc a ha S hS hr (o z))
    refine Finset.sum_le_sum fun i _ => ?_
    change (if i ∈ D then 0 else X.score i (o z)) ≤ _
    by_cases hi : i ∈ D
    · rw [ite_eq_left hi]
      split
      · exact (P.localError_mem ..).1
      · exact le_rfl
    · rw [ite_eq_right hi]
      by_cases hU : i ∈ U
      · have hT : i ∈ U ∩ T := by
          rw [← hu]
          exact Finset.mem_sdiff.mpr ⟨hU,hi⟩
        rw [ite_eq_left hU,P.world_score hT]
      · rw [ite_eq_right hU]
        have hT : i ∉ U ∩ T := fun h => hU (Finset.mem_inter.mp h).1
        exact (world_score_zero P y hT _).le
  have huse : Y.toBlocks.uses K f := by
    intro x z h
    refine hl fun i hi => ?_
    have hiK := Block.mem_region.mp hi
    rcases h _ hiK with h | h
    · exact ((hD _ h).2 (hK hiK)).elim
    · exact h i (Block.index_mem c L i)
  have mean_w {x : Ω} (hx : o x = x) (hd : ∀ i, index c L i ∈ D → x i = σ i) :
      Y.mean U x w = ∫ ξ, W ξ ∂(resample P y (U ∩ T) x).toMeasure := by
    rw [hY,hx]
    refine integral_congr_ae (resample_fixed.mono fun ξ ht => congrArg W ?_)
    refine overwrite_eq fun i hi => ?_
    rw [ht i fun h => (hD _ hi).2 (Finset.mem_inter.mp h).2]
    exact hd i hi
  have h₁ := hg.compare Y hw (fun z => hp _) hcov σ τ hf huse
  have h₂ := hg.compare Y hw (fun z => hp _) hcov τ σ hf huse
  have wσ := mean_w fixσ fun i _ => rfl
  have wτ := mean_w fixτ fun i hi => hs i (hD _ hi).1 (hD _ hi).2
  rw [hY,hY,fixσ,fixτ,wσ,wτ] at h₁ h₂
  refine abs_le.mpr ⟨?_,h₁⟩
  let e := 2 * Real.exp (-(decay*k))
  have he : e * (O.card * Real.exp charge + (∫ ξ, W ξ ∂(resample P y (U ∩ T) τ).toMeasure) +
        ∫ ξ, W ξ ∂(resample P y (U ∩ T) σ).toMeasure) =
      e * (O.card * Real.exp charge + (∫ ξ, W ξ ∂(resample P y (U ∩ T) σ).toMeasure) +
        ∫ ξ, W ξ ∂(resample P y (U ∩ T) τ).toMeasure) := by ring
  linarith only [h₂,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
