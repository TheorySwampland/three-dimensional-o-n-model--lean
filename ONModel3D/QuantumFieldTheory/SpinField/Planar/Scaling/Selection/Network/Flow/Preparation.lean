module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Given
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Prepare a single inner template in the chosen wall and approximate the outer projection at an independently chosen ratio. Both lists of coefficients respect the full symmetry group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical NonGaussian MeasureTheory
open Eliminate (low Label realize rows averaged averaged_near averaged_project realize_turn)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Outside)
open ContinuousLinearMap (adjoint)

variable {Q : FieldLaw 2} {Δ a b B : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ 44)] (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))

/-- The inner list is an exact lift of the low band. -/
structure Preparation (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (c : κ → Label a b →₀ ℝ) : Prop where
  radius : b ≤ Mobius.Table.unit/2
  project : (low Q Δ 44).orthogonalProjectionOnto.comp (realize e c Q Δ) = 1
  near : ‖realize e c Q Δ - (low Q Δ 44).subtypeL‖ ≤ 1
  symmetric : Invariant.Intertwines s (realize e c Q Δ)

/-- The outer list remains close to the energy projection after taking
the adjoint and rescaling the error by the spectral cutoff. -/
structure Exterior (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (d : κ → Outside →₀ ℝ) (B : ℝ) : Prop where
  near : ‖realize e d Q Δ - (low Q Δ 44).subtypeL‖ ≤ (B^44)⁻¹
  symmetric : Invariant.Intertwines s (realize e d Q Δ)
  norm : ‖adjoint (realize e d Q Δ)‖ ≤ 2
  error : B^44 * ‖adjoint (realize e d Q Δ) - (low Q Δ 44).orthogonalProjectionOnto‖ ≤ 1

namespace Spectrum

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {R : Spacing}

/-- The same coefficients can be used for all ratios and exterior rows,
with point positions strictly inside the chosen wall. -/
theorem prepare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hR : R.val < 1/4096) :
    ∃ c : κ → Label (R.val/32) (R.val/16) →₀ ℝ, Preparation s e c := by
  have hR₀ : 0 < R.val := R.property
  obtain ⟨c,hc,hf⟩ := rows e (Template.dense_of_cluster hν hS hp hQ s.system
    (show 0 < R.val/32 by positivity) (show R.val/32 < R.val/16 by linarith only [hR₀])
    (show R.val/16 < 1 by linarith only [hR])) zero_lt_one
  refine ⟨averaged s.system s.orthogonal e c,?_,averaged_project s.system s.orthogonal e hc,
    averaged_near s.system s.orthogonal e hf,realize_turn s.system s.orthogonal e c⟩
  unfold Mobius.Table.unit
  linarith only [hR]

theorem exterior (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hB : 1 ≤ B) :
    ∃ d : κ → Outside →₀ ℝ, Exterior s e d B := by
  have hB₀ := zero_lt_one.trans_le hB
  obtain ⟨d,_,hd⟩ := rows e (Template.dense_of_cluster hν hS hp hQ s.system
    (show (0:ℝ) < 1/4 by norm_num) (show (1:ℝ)/4 < 1/2 by norm_num)
    (show (1:ℝ)/2 < 1 by norm_num)) (show 0 < (B^44)⁻¹ by positivity)
  have h := averaged_near s.system s.orthogonal e hd
  obtain ⟨he,hg⟩ := Eliminate.dual_bound h (inv_le_one_of_one_le₀ (one_le_pow₀ hB))
  refine ⟨averaged s.system s.orthogonal e d,h,realize_turn s.system s.orthogonal e d,hg,?_⟩
  exact (mul_le_mul_of_nonneg_left he (pow_pos hB₀ _).le).trans_eq
    (mul_inv_cancel₀ (pow_pos hB₀ _).ne')

end Spectrum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
