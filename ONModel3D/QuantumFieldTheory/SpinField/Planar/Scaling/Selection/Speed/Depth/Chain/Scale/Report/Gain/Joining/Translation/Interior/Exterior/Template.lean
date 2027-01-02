module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Renew
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weight
import Mathlib.Tactic.Ring

/-! Pass decay through the actual finite linear combination of low words constituting each exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow
open Network.Flow.Mark (Book Space)
open Network.Flow.Room (Enclosure)
open Network.Flow.Joint.Density
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine (Covariant)
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain (unit_position)
open scoped Classical

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} (b : Book κ) (K : Point 2 → Space J →ₗ[J] J)
    (μ : Module.Dual ℝ J) (i : κ)
local notation "U₀" => Network.Flow.Frame.unit

set_option maxHeartbeats 1100000

theorem front_unit (he : F.ends = b.ends)
    (hf : ∀ k : Fin F.ends.count, ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧
      ∀ y : Point 2, R ≤ QFTInfra.Foundation.radius y →
        |μ (K y (Mark.word J (F.lowWord k)))| ≤ C * (QFTInfra.Foundation.radius y)⁻¹ ^ 6) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ y : Point 2, R ≤ QFTInfra.Foundation.radius y →
      |μ (K y (b.front J U₀ i))| ≤ C * (QFTInfra.Foundation.radius y)⁻¹ ^ 6 := by
  choose R C hR hC h using hf
  obtain ⟨L,hL⟩ := (Set.finite_range R).bddAbove
  refine ⟨max 1 L,∑ k, |F.ends.right i k| * C k,le_max_left ..,
    sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (hC k)),fun y hy => ?_⟩
  rw [Wall.front he U₀,map_sum,map_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun k _ => ?_
  rw [map_smul,smul_eq_mul,← Algebra.smul_def,map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h k y ((show R k ≤ L from hL ⟨k,rfl⟩).trans ((le_max_right ..).trans hy))) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
