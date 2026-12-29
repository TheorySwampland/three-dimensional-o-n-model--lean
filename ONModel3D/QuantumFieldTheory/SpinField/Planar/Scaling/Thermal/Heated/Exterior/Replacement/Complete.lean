module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Rotation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Truncating a common measurement once gives a bounded residual
on both lattices. The reverse comparison is used on that residual
before the two tails are restored. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}
open Stress.Fixed.Construction
open NonGaussian (betaChi)

variable {a T ε δ : ℝ} {n : ℕ} {F : Bond.Test}

private theorem transfer (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hT : 0 < T) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ (n : ℕ) (hn : 0 < n), 16 < a * (n:ℝ) →
      ⌊a * (n:ℝ)⌋₊ = r → ∀ F : Bond.Test, Bond.Annular a F →
      deviation ν hS p n hn a F < δ →
      (∫ σ, max (|wallHeat ν n a σ| - T) 0 ∂(freeCube r).toMeasure) ≤ ε →
      prediction (residual ν hS p n hn 0 (clipAnnular hT F)) r ≤ ε + ε := by
  obtain ⟨δ,hd,hδ⟩ := reverse_small hν ht (add_pos hT hT) hε
  refine ⟨δ,hd,?_⟩
  filter_upwards [hδ] with r hr n hn ha he F hF hf hu
  subst r
  let W := wallHeat ν n a
  let G := Bond.sample ν hS p (reciprocal n hn) F
  let Y : Observable := fun σ => trim T (W σ) - trim T (G σ)
  let r := ⌊a * (n:ℝ)⌋₊
  have hy : Continuous Y :=
    (continuous_const.max (continuous_const.min W.continuous)).sub
      (continuous_const.max (continuous_const.min G.continuous))
  have hs : DependsOn Y (box r : Set Site) := by
    intro σ τ he'
    have hx := wall_support ν ha he'
    have hg := sample_support ν hS p hF hn (fun x hx =>
      he' x (Critical.Cut.box_subset (Nat.div_le_self ..) hx))
    exact congrArg₂ (fun x y => trim T x - trim T y) hx hg
  have hb (σ) : |Y σ| ≤ T+T :=
    (abs_sub ..).trans (add_le_add (trim_abs hT _) (trim_abs hT _))
  have hm : (∫ σ, |Y σ| ∂ν.toMeasure) ≤ δ := by
    refine le_trans ?_ ((deviation_integral ν hS p hn a F).trans hf.le)
    exact integral_mono (hy.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((W.continuous.sub G.continuous).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun _ => trim_dist ..)
  exact (prediction_trim ν hS p hn ha hF hT).trans (add_le_add hu (hr Y hy.measurable hs hb hm))

theorem prepare (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (ht : Current.BoundedTwist) (hb : Bond.AnnularSource ν hS p)
    (hu' : StrictMono u) (hv' : StrictMono v)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) Q)
    (hd : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv i))) Q)
    (htail : ∀ a > (0:ℝ), ∀ ε > (0:ℝ), ∃ T > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ _ : 0 < n,
      (∫ σ, max (|wallHeat ν n a σ| - T) 0 ∂(freeCube ⌊a * (n:ℝ)⌋₊).toMeasure) ≤ ε) :
    Prepared ν hS p u hu v hv := by
  intro a ha ε hε d
  obtain ⟨T,hT,hw⟩ := htail a ha _ (half_pos hε)
  obtain ⟨δ,hδ,htr⟩ := transfer (hS := hS) (p := p) (a := a) hν ht hT (half_pos hε)
  obtain ⟨F,hF,h₁,h₂⟩ := common_annulus hν hp hb hu' hv' hc hd ha hδ
  obtain ⟨G,hG,hrot⟩ := rotate hν hS p d (truncate_annular hF hT)
  have hs : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, deviation ν hS p n hn a F < δ →
      prediction (residual ν hS p n hn d G) ⌊a * (n:ℝ)⌋₊ ≤ ε := by
    have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
    filter_upwards [hw,(tendsto_nat_floor_atTop.comp hi).eventually htr,
      hi.eventually_gt_atTop 16] with n h₃ h₄ h₅ hn h₆
    rw [hrot]
    exact (h₄ _ hn h₅ rfl F hF h₆ (h₃ hn)).trans_eq (add_halves ε)
  exact ⟨G,hG,((hu'.tendsto_atTop.eventually hs).and h₁).mono fun i hi => hi.1 (hu i) hi.2,
    ((hv'.tendsto_atTop.eventually hs).and h₂).mono fun i hi => hi.1 (hv i) hi.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
