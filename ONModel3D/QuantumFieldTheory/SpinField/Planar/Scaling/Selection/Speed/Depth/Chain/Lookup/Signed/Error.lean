module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial derivative error costs only a second moment of the
whole coarse vector. Away from the accuracy box a uniform derivative
bound is absorbed by its squared norm. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

open Gain (projected projected_cost)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B C L ε V : ℝ} {l : ℕ} {U D : E → E →L[ℝ] ℝ}

theorem gradient_error (hε : 0 ≤ ε) (hL : B + C ≤ ε * L)
    (hu : ∀ x, ‖U x‖ ≤ B) (hd : ∀ x, ‖D x‖ ≤ C)
    (hc : ∀ x, ‖x‖ ≤ L → ‖U x - D x‖ ≤ ε) (x : E) :
    |U x x - D x x| ≤ ε * (1 + ‖x‖^2) := by
  rw [← Real.norm_eq_abs,← sub_apply]
  refine ((U x - D x).le_opNorm x).trans ?_
  by_cases hx : ‖x‖ ≤ L
  · refine (mul_le_mul_of_nonneg_right (hc x hx) (norm_nonneg x)).trans
      (mul_le_mul_of_nonneg_left ?_ hε)
    nlinarith only [sq_nonneg (‖x‖ - 1)]
  have hb := (norm_sub_le (U x) (D x)).trans ((add_le_add (hu x) (hd x)).trans
    (hL.trans (mul_le_mul_of_nonneg_left (not_le.mp hx).le hε)))
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ?_
  rw [mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hε

theorem projected_error (hl : 1 ≤ l) {X : Ω → E} (hx : Continuous X)
    (hv : (∫ σ, ‖X σ‖^2 ∂(freeCube (reference l)).toMeasure) ≤ V)
    (hε : 0 ≤ ε) (hL : B + C ≤ ε * L)
    (hu' : Continuous U) (hd' : Continuous D) (hu : ∀ x, ‖U x‖ ≤ B) (hd : ∀ x, ‖D x‖ ≤ C)
    (hc : ∀ x, ‖x‖ ≤ L → ‖U x - D x‖ ≤ ε) :
    projected l (fun σ => U (X σ) (X σ)) ≤
      ε * (1+V) + projected l (fun σ => D (X σ) (X σ)) := by
  refine projected_cost hl ((hu'.comp hx).clm_apply hx) ((hd'.comp hx).clm_apply hx) ?_
  have hi : Integrable (fun σ => ‖X σ‖^2) (freeCube (reference l)).toMeasure :=
    (hx.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (((integrable_const (1:ℝ)).add hi).const_mul ε)
    (.of_forall fun σ => gradient_error hε hL hu hd hc (X σ))).trans ?_
  rw [integral_const_mul,integral_add' (integrable_const _) hi]
  simp only [integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed
end
