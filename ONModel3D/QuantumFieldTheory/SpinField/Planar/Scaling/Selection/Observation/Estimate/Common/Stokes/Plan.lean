module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Regular

/-! A single joint bound controls both conditioning on each spin and
integrating the affine and higher terms of a local table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress Stress.Fixed Stress.Fixed.Construction
open Mesh Response MeasureTheory QFTInfra.Foundation
open Response.Root (Weight Joint weights residualWeights correction_joint weights_joint
  smooth_quadratic smooth_remainder raw raw_add raw_congr)

variable {P : Grid.Plan} {ν : Grid.Law} {a B D M h C : ℝ} {r : ℕ}
    {e : P.Ω → Point 2} {A : Potential}

theorem plan (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hh : 0 < h) (hm : Measurable e) (he : ∀ t, ‖e t‖ ≤ h)
    (hs : 2 * (h*M) ≤ 1/4) (hv : Flux.Regular (Flux.field (velocity A)) C) (o : Point 2) :
    let V := Flux.field (velocity A)
    Joint P ν M (fullWeights P e h o A) ∧
      ∀ ℓ K : ℝ,
        let read := raw ν ℓ M K P.law P.data
        read (fullWeights P e h o A) =
          read (weights P (Stress.strain (velocity A) o)) +
          read (residualWeights P e h o (Flux.quadratic V o)) +
          read (residualWeights P e h o (Flux.remainder V o)) := by
  have hC := hv.pos
  have h₀ := weights_joint hp ha hB hM (Stress.strain (velocity A) o)
  have h₁ := correction_joint hp ha hB hM hh hm he (by positivity : 0 ≤ 24 * C)
    (smooth_quadratic _ o) (hv.quadratic_bound o (by positivity))
  have h₂ := correction_joint hp ha hB hM hh hm he (by positivity : 0 ≤ 24 * C)
    (smooth_remainder hv.smooth o) (hv.remainder_bound o (by positivity))
  constructor
  · refine ((h₀.add h₁).add h₂).congr ?_
    exact fun t _ _ _ hi b => (split A (hp.regular t).center hh hM (he t) hs o hi b).symm
  · intro ℓ K
    dsimp only
    rw [← raw_add h₀.sections h₁.sections,← raw_add (h₀.add h₁).sections h₂.sections]
    exact raw_congr ν ℓ K (fun t _ _ _ hi b => split A (hp.regular t).center hh hM (he t) hs o hi b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
