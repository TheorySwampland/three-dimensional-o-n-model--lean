module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Sample

/-! Apply the actual free-cube costs to a one-parameter stress
variation, obtaining the two bounds for the packing comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Packing (sites History price)
open Detection.Mixing (borel Priced)
open Detection.Positive.Cross (Space Frame)
open Stress.Fixed.Gap.Compact (ProductControl)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {S : Finset E}
    {ι : Type*} {l : Filter ι} {X : ι → Observable} {r : ι → ℕ}
    {C U L M a : ℝ}

variable [MeasurableSpace E] {ν : Measure E}
    {η : Type*} [Fintype η] {G : List (E × η) → ℝ → ℝ}
    {c δ D : ℝ}

/-- The external point is moved through the separated stress shell.
The rough cost may depend on the chosen probe and on the exterior label.
A configuration outside the chosen shell may be extended by zero. -/
structure Variation (l : Filter ι) (ν : Measure E) (X : ι → Observable)
    (r : ι → ℕ) (c δ M L : ℝ) (G : List (E × η) → ℝ → ℝ) : Prop where
  first : ∀ s, History c s → G s 0 ≠ 0 → Start l X r (Packing.sites s) M L (G s 0)
  sample : ∃ R ≥ (0:ℝ), ∀ s, History c s → ∀ t ∈ Set.Icc (0:ℝ) 1,
    G s t ≠ 0 → Sample l X r (Packing.sites s) M R (G s t)
  insert : ∀ s, History c s → ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ K : E → η → ℝ,
    Packing.Active ν c δ s K ∧ AEStronglyMeasurable (Packing.addOne G s t K) ν ∧
      HasDerivAt (G s) (∫ y, Packing.addOne G s t K y ∂ν) t

omit [MeasurableSpace E] in
private theorem increase {a b : ℝ} (hc : 0 ≤ C) (he : C ≤ D)
    (hm : 0 ≤ M) (hb : 0 ≤ b)
    (h : |a| ≤ price S * (C*M)^S.card * b) :
    ‖a‖ ≤ price S * (D*M)^S.card * b := by
  rw [Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hc hm) (mul_le_mul_of_nonneg_right he hm) _)
      (Packing.price_pos _).le) hb)

theorem Variation.hierarchy (h : Variation l ν X r c δ M L G)
    (hC : ProductControl (XY.freeState betaChi) C) (hc : 0 < C)
    (hD : WallCost D) (hd : 0 < D)
    (hu : 0 ≤ U) (hm : 0 ≤ M) (hl : 0 ≤ L) (hx : Priced l r X U) :
    ∃ b ≥ (0:ℝ), Packing.Hierarchy ν c (max C D * M) δ (D^2*U*L) b G := by
  obtain ⟨R,hR,hg⟩ := h.sample
  refine ⟨C^2*U*R,by positivity,fun s hs => ?_,fun s hs t ht => ?_,h.insert⟩
  · by_cases he : G s 0 = 0
    · rw [he,norm_zero]
      exact mul_nonneg (Packing.density_nonneg (by positivity) _) (by positivity)
    exact increase hd.le (le_max_right ..) hm (by positivity) ((h.first s hs he).bound hD hd hu hx)
  by_cases he : G s t = 0
  · rw [he,norm_zero]
    exact mul_nonneg (Packing.density_nonneg (by positivity) _) (by positivity)
  exact increase hc.le (le_max_left ..) hm (by positivity) ((hg s hs t ht he).bound hC hc hu hR hx)

theorem Variation.estimate {B : ℝ} {K : ℕ} (h : Variation l ν X r c δ M L G)
    (hC : ProductControl (XY.freeState betaChi) C) (hc : 0 < C)
    (hD : WallCost D) (hd : 0 < D)
    (hu : 0 ≤ U) (hm : 0 ≤ M) (hl : 0 ≤ L) (hx : Priced l r X U)
    (hg : Packing.Geometry ν c B K) (hδ : 0 ≤ δ)
    (hs : δ * (max C D * M) * Packing.rate c B K ≤ 1/2) :
    |G [] 1| ≤ 2 * (D^2*U*L) := by
  obtain ⟨b,hb,hv⟩ := h.hierarchy hC hc hD hd hu hm hl hx
  rw [← Real.norm_eq_abs]
  exact hv.twice hg (by positivity) hδ (by positivity) hb hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
