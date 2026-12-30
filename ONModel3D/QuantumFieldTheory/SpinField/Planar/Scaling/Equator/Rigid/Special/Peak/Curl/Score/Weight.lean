module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Contract
import Mathlib.Tactic.Linarith

/-! For moment estimates replace the full coefficients away from included
tuples by their affine, quadratic and remainder decomposition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Response.Root (Weight weights residualWeights raw Bounded)

variable {ν : Grid.Law} {h M K a D L : ℝ} {r : ℕ} {B : Stokes.Potential}
    {P : Grid.Plan} {e : P.Ω → Point 2}

def totalWeights (P : Grid.Plan) (e : P.Ω → Point 2) (h : ℝ) (o : Point 2)
    (B : Stokes.Potential) : P.Ω → Weight P.I :=
  let V := Flux.field (Stokes.velocity B)
  weights P (Stress.strain (Stokes.velocity B) o) +
    residualWeights P e h o (Flux.quadratic V o) +
    residualWeights P e h o (Flux.remainder V o)

theorem measurable_total (hp : P.Valid ν M a D L r) (he : Measurable e)
    (h : ℝ) (o : Point 2) (B : Stokes.Potential) (n i b) :
    Measurable (fun t => totalWeights P e h o B t n i b) := by
  let V := Stokes.velocity B
  exact ((Response.Root.measurable_affine hp.measurable (Stress.strain V o) n i b).add
    (Response.Root.measurable_correction hp.measurable he
      (Response.Root.smooth_quadratic _ o) h o n i b)).add
    (Response.Root.measurable_correction hp.measurable he
      (Response.Root.smooth_remainder (Flux.field_smooth V) o) h o n i b)

theorem raw_total (hp : P.Valid ν M a D L r) (hh : 0 < h) (hM : 1 ≤ M)
    (he : ∀ t, ‖e t‖ ≤ h) (hs : 2 * (h*M) ≤ 1/4) (o : Point 2) (B : Stokes.Potential)
    (ℓ c : ℝ) :
    raw ν ℓ M c P.law P.data (Stokes.fullWeights P e h o B) =
      raw ν ℓ M c P.law P.data (totalWeights P e h o B) :=
  Response.Root.raw_congr (P := P) ν ℓ c fun t _ _ _ hi b =>
    Stokes.split B (hp.regular t).center hh hM (he t) hs o hi b

theorem total_bound (hp : P.Valid ν M a D L r) (hh : 0 < h) (hM : 1 ≤ M)
    (he : ∀ t, ‖e t‖ ≤ h) (hs : 2 * (h*M) ≤ 1/4) (o : Point 2) (hK : 0 < K)
    (ha : ∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (B i j) y‖ ≤ K) (t : P.Ω) :
    Bounded (P.data t) M (10^9*K) (totalWeights P e h o B t) := by
  have hv := Stokes.regular B hK (fun i j => ha i j 3 (by decide))
    (fun i j => ha i j 4 le_rfl)
  have ht := (hp.regular t).center
  have hC : 0 ≤ 24 * (6*K) := by positivity
  have h₀ := Response.Root.bounded_affine ht hM (by positivity : 0 ≤ 6*K)
    (Stokes.strain_bound B o (fun i j => ha i j 2 (by decide) o))
  have h₁ := Response.Root.correction_bound ht hh hM (he t) hC
    (hv.quadratic_bound o (by positivity))
  have h₂ := Response.Root.correction_bound ht hh hM (he t) hC
    (hv.remainder_bound o (by positivity))
  have hsmall (j : ℕ) : (h*M)^j ≤ 1 :=
    pow_le_one₀ (by positivity) (by linarith only [hs])
  intro n hn i hi b
  simp only [totalWeights,Pi.add_apply]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add (h₀ n hn i hi b) (h₁ n hn i hi b))) (h₂ n hn i hi b)).trans ?_)
  rw [← add_mul,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ 180 * (6*K) + 50000 * (24 * (6*K)) * 2 ^ (1+3) * 1 +
        50000 * (24 * (6*K)) * 2 ^ (2+3) * 1 := by
      gcongr <;> exact hsmall _
    _ ≤ _ := by norm_num; linarith only [hK]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
end
