module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path.Field

/-! After summing the residual field paths, swapping the two amplitudes
of the zero-field model bounds a decreasing test of the depleted first
amplitude by the same test of the transverse amplitude. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path

open MeasureTheory FixedCenter.Large

variable {I : Type} {Ω : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {u : Ω → ℝ} {ξ q : Ω → I → ℝ} {A : I → I → ℝ} {c : I → ℝ}
  {F : (I → ℝ) → ℝ}

theorem compare (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (hu : Continuous u) (hu0 : ∀ σ, 0 ≤ u σ)
    (hξ : Continuous ξ) (hq : Continuous q)
    (hx : ∀ σ, ξ σ ∈ Set.Icc 0 1) (_hy : ∀ σ, q σ ∈ Set.Icc 0 1)
    (hF : Continuous F) (hanti : AntitoneOn F (Set.Icc 0 1))
    (hswap : ∀ (l : List I) (f g : (I → ℝ) → ℝ), Continuous f → Continuous g →
      (∫ σ, u σ * (g (q σ) * S l f (ξ σ)) ∂μ) = ∫ σ, u σ * (f (q σ) * S l g (ξ σ)) ∂μ)
    (j : I) :
    (∫ σ, u σ * (Wick.partition A (q σ) *
      Wick.path A (fun k y => c k * Sign.mass A c y * F y) j (ξ σ)) ∂μ) ≤
      ∫ σ, u σ * (Wick.partition A (q σ) * F (q σ) * Sign.first A c j (ξ σ)) ∂μ := by
  have hz : Continuous (Wick.partition A) := Wick.continuous_partition
  let w : Weights I Ω := {
    x := ξ
    left := fun σ => u σ * Wick.partition A (q σ)
    right := fun σ => u σ * (Wick.partition A (q σ) * F (q σ))
    amplitudes := hx
    nonneg := fun σ => mul_nonneg (hu0 σ) (Wick.partition_pos _).le
    continuous := hξ
    continuous_left := hu.mul (hz.comp hq)
    continuous_right := hu.mul ((hz.comp hq).mul (hF.comp hq)) }
  have hzero : Relation μ w (fun x => Wick.partition A x * F x) (Wick.partition A) := by
    refine ⟨hz.mul hF, hz, fun l => ?_⟩
    have he := hswap l (fun x => Wick.partition A x * F x) (Wick.partition A) (hz.mul hF) hz
    simpa only [w, mul_assoc] using he.le
  have hm := relation_mass hs hA hc hF hanti hzero
  have h := (Relation.path hA (fun k => hm.const_mul (hc k)) j).bound []
  simpa only [w, S, Sign.first_path hs, mul_assoc] using h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path
