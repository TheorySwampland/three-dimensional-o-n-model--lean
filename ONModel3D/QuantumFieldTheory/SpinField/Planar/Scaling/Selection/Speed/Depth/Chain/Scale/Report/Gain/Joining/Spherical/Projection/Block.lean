module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Place
import Mathlib.Tactic.Positivity

/-! The sum of all selected representatives in one parent has
a controlled distributed lift. Apply this construction in parallel
at all parent cells before any spatial reweighting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

variable {X Y I E : Type*} [Fintype X] [Fintype Y] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def bundle (B : Y → E →L[ℝ] W) : (Y → E) →L[ℝ] (Y → W) :=
  ContinuousLinearMap.pi fun y => (B y).comp (ContinuousLinearMap.proj y)

theorem bundle_bound {C : ℝ} (hc : 0 ≤ C) {B : Y → E →L[ℝ] W} (h : ∀ y, ‖B y‖ ≤ C) :
    ‖bundle B‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun a =>
    (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ C * ‖a‖)).mpr fun y => ?_
  exact ((B y).le_of_opNorm_le (h y) (a y)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm a y) hc)

omit [Fintype Y] in
theorem bundle_weight (s : Y → ℝ) (B : Y → E →L[ℝ] W) (a : Y → E) :
    weight s (bundle B a) = bundle B (weight s a) := by
  funext y
  exact (map_smul (B y) (exp (s y)) (a y)).symm

def addChild (L : E ≃L[ℝ] E) (S : I → E →L[ℝ] W) : (I → E) →L[ℝ] W :=
  ∑ i, (S i).comp (L.toContinuousLinearMap.comp (ContinuousLinearMap.proj i))

theorem addChild_apply (L : E ≃L[ℝ] E) (S : I → E →L[ℝ] W) (a : I → E) :
    addChild L S a = ∑ i, S i (L (a i)) := by
  rw [addChild,_root_.sum_apply]
  rfl

structure Row (Q : V →L[ℝ] (Y → E)) (T : (X → E) →L[ℝ] V)
    (e : Y × I ↪ X) (put : (Y → W) →L[ℝ] V) (C : ℝ) where
  read : Y → W →L[ℝ] E
  moved : Y → I → E →L[ℝ] W
  scale : E ≃L[ℝ] E
  localize : ∀ a y, Q (put a) y = read y (a y)
  sum : ∀ a, T (place e a) = put fun y => ∑ i, moved y i (scale (a y i))
  bounded : ∀ y i, ‖moved y i‖ ≤ C
  close : ∀ y i, ‖1 - (read y).comp (moved y i)‖ ≤ 1/2
  inverse : ∀ x, ‖scale.symm x‖ ≤ (Fintype.card I : ℝ) * C * ‖x‖

variable [CompleteSpace E] [Nonempty I] {Q : V →L[ℝ] (Y → E)}
    {T : (X → E) →L[ℝ] V} {e : Y × I ↪ X} {put : (Y → W) →L[ℝ] V} {C : ℝ}

omit [Fintype X] in
theorem Row.blocks (h : Row Q T e put C) (hc : 0 ≤ C) :
    ∃ (R : Y → E →L[ℝ] (I → E)) (B : Y → E →L[ℝ] W),
      (∀ y, ‖R y‖ ≤ 2*C) ∧ (∀ y, ‖B y‖ ≤ 2*C) ∧
      (∀ x, Q (T (send e R x)) = x) ∧ (∀ x, T (send e R x) = put (bundle B x)) := by
  choose R hr using fun y => distribute (h.read y) (h.moved y) h.scale
    (addChild h.scale (h.moved y)) hc (h.bounded y) (h.close y) h.inverse (addChild_apply _ _)
  let B (y : Y) := (addChild h.scale (h.moved y)).comp (R y)
  have he (x : Y → E) : T (send e R x) = put (bundle B x) := by
    rw [send_eq,h.sum]
    exact congrArg put (funext fun y => (addChild_apply h.scale (h.moved y) (R y (x y))).symm)
  refine ⟨R,B,fun y => (hr y).2.1,fun y => (hr y).2.2,fun x => ?_,he⟩
  rw [he]
  funext y
  rw [h.localize]
  exact (hr y).1 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
