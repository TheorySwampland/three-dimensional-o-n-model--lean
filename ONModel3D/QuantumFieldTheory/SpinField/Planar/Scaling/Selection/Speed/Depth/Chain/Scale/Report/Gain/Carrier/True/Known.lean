module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Load
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Resampling reads only the letters of the resampled blocks. Two
samples with the same letters near the centre give almost the same
mean of a test of the central spins, whatever their outer letters and
spins are. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction (Animal.Rooted)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Probe
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor Word)
open Block (region)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L N : ℕ} {P : Sensor A c L}

theorem weight_split (P : Sensor A c L) (x : Site → A) {V : Finset Site} (hV : V ⊆ box N) :
    P.weight ((box N).restrict x) = fun τ => chance P x (box N \ V) τ * chance P x V τ := by
  funext τ
  rw [chance,chance,Finset.prod_sdiff hV]
  change (∏ i : ↥(box N), (P.read τ i.val).mass (x i.val)) = _
  exact Finset.prod_coe_sort (box N) fun i => (P.read τ i).mass (x i)

/-- Only the letters of the resampled blocks enter. -/
theorem resample_chance (P : Sensor A c L) (x : Site → A) {V : Finset Site} (hV : V ⊆ box N)
    {f : Ω → ℝ} (hf : Measurable f) (σ : Ω) :
    (∫ τ, f τ ∂(resample P ((box N).restrict x) V σ).toMeasure) =
      total (region c L V) (fun τ => f τ * chance P x V τ) σ /
        total (region c L V) (chance P x V) σ := by
  have hd : Disjoint (box N \ V) V := Finset.sdiff_disjoint
  have h₁ : total (region c L V) (fun τ => f τ * P.weight ((box N).restrict x) τ) σ =
      chance P x (box N \ V) σ * total (region c L V) (fun τ => f τ * chance P x V τ) σ := by
    rw [← total_pull (chance_away P x hd)]
    refine congrArg (fun F => total (region c L V) F σ) (funext fun τ => ?_)
    rw [weight_split P x hV]
    ring
  rw [resample_mean hf,h₁,part,weight_split P x hV,total_pull (chance_away P x hd),
    mul_div_mul_left _ _ (chance_pos ..).ne']

theorem resample_same (P : Sensor A c L) {M : ℕ} {x x' : Site → A} {V : Finset Site}
    (hV : V ⊆ box N) (hV' : V ⊆ box M) (h : ∀ i ∈ V, x i = x' i) (σ : Ω) :
    resample P ((box N).restrict x) V σ = resample P ((box M).restrict x') V σ := by
  have he : chance P x V = chance P x' V := funext fun τ =>
    Finset.prod_congr rfl fun i hi => by rw [h i hi]
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s hs => ?_
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  have hi (μ : Measure Ω) : μ.real s = ∫ τ, s.indicator (fun _ => (1:ℝ)) τ ∂μ :=
    (integral_indicator_one hs).symm
  rw [hi,hi,resample_chance P x hV (measurable_const.indicator hs),
    resample_chance P x' hV' (measurable_const.indicator hs),he]

/-- Two arbitrary samples and a reserve for each of them. -/
theorem resample_near {y : Word A N} {U O : Finset Site} {K : Finset Site} {k : ℕ}
    (hg : Guard U O K k) {W : Ω → ℝ} {B : ℝ} (hW : Test W B) (hp : ∀ z, 0 ≤ W z)
    (hc : ∀ o ∈ O, ∀ S : Finset Site, S.card ≤ k → Animal.Rooted o S →
      ∀ z, Real.exp (2 * ∑ i ∈ S, if i ∈ U then P.localError i y z else 0) ≤ W z)
    {f : Ω → ℝ} (hf : Test f 1) (hl : DependsOn f (region c L K : Set Site)) (σ τ : Ω) :
    |(∫ ξ, f ξ ∂(resample P y U σ).toMeasure) - ∫ ξ, f ξ ∂(resample P y U τ).toMeasure| ≤
      2 * Real.exp (-(decay*k)) * (O.card * Real.exp charge +
        (∫ ξ, W ξ ∂(resample P y U σ).toMeasure) + ∫ ξ, W ξ ∂(resample P y U τ).toMeasure) := by
  let X := P.world U y
  have hcov : Covers X O k W := by
    intro o ho S hS hr z
    refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ zero_le_two)) (hc o ho S hS hr z)
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ U
    · rw [ite_eq_left hi,P.world_score hi]
    · rw [ite_eq_right hi,world_score_zero P y hi]
  have huse : X.toBlocks.uses K f := Block.uses_iff.mpr hl
  have h₁ := hg.compare X hW hp hcov σ τ hf huse
  have h₂ := hg.compare X hW hp hcov τ σ hf huse
  change _ - _ ≤ _ * (_ + (∫ ξ, W ξ ∂(resample P y U σ).toMeasure) +
    ∫ ξ, W ξ ∂(resample P y U τ).toMeasure) at h₁
  change _ - _ ≤ _ * (_ + (∫ ξ, W ξ ∂(resample P y U τ).toMeasure) +
    ∫ ξ, W ξ ∂(resample P y U σ).toMeasure) at h₂
  rw [add_right_comm] at h₂
  exact abs_sub_le_iff.mpr ⟨h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
