module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Block
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single transfer has a right inverse with simultaneous
bounds for every choice of spatial center. Its image is a sum of
parent representatives, so the weights there cancel exactly. -/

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

variable {Z : Type*}

/-- The two bounds are imposed on the backward map and the
composite. The forward map on unrestricted coordinates can be large. -/
structure Back (Q : V →L[ℝ] (Y → E)) (T : (X → E) →L[ℝ] V)
    (r : Z → X → ℝ) (s : Z → Y → ℝ) (P : Z → V ≃L[ℝ] V) (K : ℝ) where
  R : (Y → E) →L[ℝ] (X → E)
  right : ∀ x, Q (T (R x)) = x
  small : ‖R‖ ≤ K
  lift : ‖T.comp R‖ ≤ K
  weighted : ∀ z, ‖conjugate (weight (s z)) (weight (r z)) R‖ ≤ K
  localize : ∀ z x, P z (T (R x)) = T (R (weight (s z) x))

variable [CompleteSpace E] [Nonempty I] {Q : V →L[ℝ] (Y → E)}
    {T : (X → E) →L[ℝ] V} {e : Y × I ↪ X} {put : (Y → W) →L[ℝ] V} {C : ℝ}

theorem Row.back (h : Row Q T e put C) (hc : 1 ≤ C) (hp : ‖put‖ ≤ C)
    (r : Z → X → ℝ) (s : Z → Y → ℝ) (P : Z → V ≃L[ℝ] V)
    (hs : ∀ z y i, exp (r z (e (y,i)) - s z y) ≤ 2)
    (hw : ∀ z a, P z (put a) = put (weight (s z) a)) :
    Nonempty (Back Q T r s P (4*C^2)) := by
  have hc' := zero_le_one.trans hc
  obtain ⟨R,B,hr,hb,he,ha⟩ := h.blocks hc'
  have h₁ : 2*C ≤ 4*C^2 := by nlinarith
  have h₂ : C*(2*C) ≤ 4*C^2 := by nlinarith [sq_nonneg C]
  have h₃ : 2*(2*C) ≤ 4*C^2 := by nlinarith
  refine ⟨send e R,he,(send_bound e (by positivity) hr).trans h₁,?_,
    fun z => (send_weight e (by positivity) hr _ _ (hs z)).trans h₃,?_⟩
  · have hcomp : T.comp (send e R) = put.comp (bundle B) := ContinuousLinearMap.ext ha
    rw [hcomp]
    exact (put.opNorm_comp_le _).trans ((mul_le_mul hp (bundle_bound (by positivity) hb)
      (norm_nonneg _) hc').trans h₂)
  intro z x
  rw [ha,ha,hw,bundle_weight]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
