module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Thermal
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Field

/-! The coordinate-cutoff thermal budget, and its identification with the observed
chart velocity. The budget does not depend on how the gradient is extended away
from the interpolation graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι : Type} [Fintype ι] {d : ι → ℝ} {σ L k J : ℝ}
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π ρ : Measure ((ι → ℝ) × (ι → ℝ))} {p q a b : (ι → ℝ) → ℝ}
    {Sp Sq : (ι → ℝ) → ι → ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))
variable {r s : ℝ} {g : (ι → ℝ) → ι → ℝ}

omit [Fintype ι] in
theorem weightBound_clip (hr : 0 < r) (hd : ∀ i, 0 < d i) :
    WeightBound (Coordinate.clip r ∘ d) (Coordinate.scale r) :=
  ⟨(Coordinate.scale_pos hr).le, fun i => Coordinate.abs_clip_le hr (hd i).le,
    fun i => Coordinate.abs_clip_sub_le hr (hd i).le⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem predictionLoss_field [IsProbabilityMeasure π] (hg : Coordinate.Gradient π c s L g)
    (hr : 0 < r) (hd : ∀ i, 0 < d i) (hL : 0 ≤ L)
    (hp : HasDensity (Icc 0 d) p μ) (hq : HasDensity (Icc 0 d) q ν)
    (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) (hσ : 0 < σ) :
    predictionLoss (π.map (point s)) id
      (Coordinate.field r d g ∘ Coordinate.encode r d) σ =
      weightedLoss π (Coordinate.clip r ∘ d) c σ s := by
  obtain ⟨_, hφ⟩ := hg.field_lipschitz hr hd hL
  refine predictionLoss_eq_weightedLoss
    (hφ.continuous.measurable.comp (Coordinate.measurable_encode r d))
    (L := L) (fun x i => hg.field_bounded hr hd _ i) ?_ hσ
  exact (hg.field_point_ae hr hp hq hs hπ).mono fun _ hu => funext hu

theorem predictionLoss_gradient [IsProbabilityMeasure π] (hg : Coordinate.Gradient π c s L g)
    (hr : 0 < r) (hd : ∀ i, 0 < d i) (hσ : 0 < σ) :
    predictionLoss (π.map (point s)) id (fun x => weighted (Coordinate.clip r ∘ d) x (g x)) σ =
      weightedLoss π (Coordinate.clip r ∘ d) c σ s := by
  have hm := weightBound_clip hr hd
  refine predictionLoss_eq_weightedLoss
    (hm.measurable measurable_id hg.lipschitz.choose_spec.continuous.measurable)
    (fun x => hm.weighted_bound x (hg.bounded x)) ?_ hσ
  filter_upwards [Measure.support_mem_ae] with u hu
  exact congrArg (weighted _ _) (hg.eq u hu)

variable [DecidableEq ι]

theorem thermal_clip (hr : 0 < r) (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (h : Cross (Icc 0 d) p q)
    (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J)
    (hπ : IsOptimal μ ν (cost c) π) (hσ : 0 < σ) :
    (∫ s in (0 : ℝ)..1, weightedLoss π (Coordinate.clip r ∘ d) c σ s) ≤
      σ ^ 2 * ((4 * k + 4 * (Coordinate.scale r)^2) * (∫ u, cost c u ∂π) + 2 * J) :=
  thermal hd hp hq h hSp hSq hc hB hJ hπ (weightBound_clip hr hd) hσ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
