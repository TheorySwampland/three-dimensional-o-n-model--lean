module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Projection.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Scale.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Residual

/-! The thermal wall gain dominates the Taylor loss at fine physical pitch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ContDiff
open Stress (position)
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common.Stokes (pairing probe kernel windowBox grid factor)
open Selection.Observation.Estimate.Discrete.Common.Stokes (reportBox)

open Response.Local (cost width)
open Response.Coarse (positive depth_pos tendsto_spacing absorb)

variable {S : LatticeFamily} {Q : FieldLaw 2} {p ρ A ε : ℝ} {j : ℕ} {Z : Observable → Prop}

theorem tendsto_cost (he : p + j = 3 + ε) (hε : 0 < ε) (A C K : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun h : ℝ => C * (R * width A h)^p * cost j A K 24 h)
      (𝓝[>] 0) (𝓝 0) := by
  have hm := tendsto_spacing.rpow_const (Or.inr (half_pos hε).le)
  rw [Real.zero_rpow (half_pos hε).ne'] at hm
  have ht : Tendsto (fun h : ℝ => h ^ ε * depth A h ^ (24 + (3 + ε))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hm
    filter_upwards [absorb hε A (24 + (3 + ε)),Response.Coarse.positive,depth_pos A] with h hc hh hd
    rwa [Real.norm_of_nonneg (by positivity)]
  have hu := ht.const_mul (C * R ^ p * K)
  rw [mul_zero] at hu
  refine hu.congr' ?_
  filter_upwards [Response.Coarse.positive,depth_pos A] with h hh hd
  exact (Response.Local.gain_cost (A := A) hh hd hR C K 24 he).symm

theorem Sequence.gained (r : Sequence S Q) (hg : Taylor.Gain p Z)
    (hp : 0 < p) (he : p + j = 3 + ε) (hε : 0 < ε) (hA : 0 ≤ A)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop,
      ∀ X, Taylor.Reading (r.b i) (reportBox (r.n i) A h) X (cost j A K 24 h) →
        Z X → Volume.prediction (r.b i) X ⌊ρ * r.n i⌋₊ ≤ δ := by
  obtain ⟨R,θ,C,hθ,hC,hg⟩ := hg
  have ht := tendsto_cost he hε A C K (show 0 < 206/ρ by positivity)
  filter_upwards [radii hA hρ (max 1 R),ht.eventually_le_const hδ] with h hr hc
  filter_upwards [r.fine.eventually hr,r.mass.eventually_le_const hθ]
    with i ⟨_,hr,hs,hq⟩ hm X hX hZ
  have hL : (⌊ρ * r.n i⌋₊:ℝ) ≤ r.n i :=
    (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu)
  have hm' := (mul_le_mul_of_nonneg_right hL
    (m_nonneg (Length.in_band (r.b i).property))).trans hm
  refine (hg _ _ _ _ _ ((le_max_left ..).trans hr)
    ((le_max_right ..).trans hr) hs hm' hX hZ).trans (le_trans ?_ hc)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hq hp.le) hC.le) hX.nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
