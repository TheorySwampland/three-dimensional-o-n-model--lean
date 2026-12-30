module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Digit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The heated action of a fixed matrix with nonnegative entries differs
from its vacuum mean by at most a constant times the square root of the ratio
of its size to the heat time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Recovery.Plane.Sheet.Mirror
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Stress.Fixed.Construction (freeCube prediction_le_integral freeCube_interior)
open Stress.Fixed.Gap.Free.Reading.Cluster (bounded_centered centered_support gain)
open Equator.Rigid.Special.Axis.Purity.Insert (sandwich sandwich_sub sandwich_smul sandwich_congr step_pow step_adjoint Plays)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config}

local notation "Ω" => UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure

/-- The error after subtracting the vacuum contribution in a single matrix element. -/
def error (T : Whole ν →L[ℂ] Whole ν) (y : Whole ν) : ℂ :=
  ⟪y,T y⟫_ℂ - ⟪Ω,T Ω⟫_ℂ * ⟪y,y⟫_ℂ

theorem fixed (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ R n : ℕ, 10*r ≤ R → 16*R ≤ 2*n →
      ∀ s : Finset Bit, neighborhood (area s) ⊆ box r →
      ∀ M : Matrix (Row s) (Row s) ℂ, (∀ i j, 0 ≤ M i j) → ‖M‖ ≤ 1 →
      ∀ x : Whole ν, ‖error (Edge.digit hν s M) ((step hν ^ n) x)‖ ≤
        C * Real.sqrt ((r:ℝ)/R) * ‖x‖ ^ 2 := by
  obtain ⟨A,hA,ha⟩ := gain hν Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := Insert.sandwich_bound hν Current.bounded_twist
  refine ⟨B*A,by positivity,?_⟩
  filter_upwards [ha,eventually_gt_atTop (0:ℕ)] with r hr h₀ R n hR hn s hs M hm hM x
  have hz := reading_bounded M
  have hd := (reading_support M).mono (Finset.coe_subset.mpr hs)
  have hd' := hd.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (show r ≤ R by omega)))
  have h₁ := hr R hR (reading M) hz hd
  have h₂ := (reading_price M hm h₀ hs).trans hM
  have h₃ := h₁.trans (mul_le_of_le_one_right (by positivity) h₂)
  have h₄ := hb R _ _ (by omega) hn hn _ (bounded_centered ν hz) (centered_support ν hd')
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left h₃ hB.le)
  have he := digit_center hν M hm (n := n) (by omega) x
  rw [error,he]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ h₅ x)
    (norm_nonneg x)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
