module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Chart

/-! Bounded prediction on the exterior controls the radial
pairing with the image of an arbitrary local observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress.Shear.Net (localSpace)
open Stress.Shear.Net.Window (Atom placed reflected placed_total reflected_isometry)
open Stress.Shear.Net.Packet (inclusion inclusion_dense linear linear_apply)
open Infrared.Moving (Chart word word_inside placed_word)
open Planar.Recovery.Layer.Match.Sphere (unit)
open scoped InnerProductSpace

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

abbrev Interior (μ : FieldLaw 2) := localSpace μ 0 unit.val

def Predicts (h : Chart μ K Δ) (P : Interior μ) (C : ℝ) : Prop :=
  ∃ X : Stress.Shear.Net.Space μ, ‖X‖ ≤ C ∧ ∀ a : Atom,
    ⟪P.val,reflected h.regular.products Δ 0 unit a⟫_ℝ =
      ⟪X,reflected h.regular.products Δ 0 unit a⟫_ℝ

theorem Predicts.bound {h : Chart μ K Δ} {P : Interior μ} {C : ℝ}
    (d : Predicts h P C) (Y : Interior μ) :
    |⟪h.contract P,h.contract Y⟫_ℝ| ≤ C * ‖Y‖ := by
  obtain ⟨X,hx,he⟩ := d
  let W := reflected h.regular.products Δ 0 unit
  let V := fun a : Atom => Stress.Shear.Net.Window.radial K Δ a.val
  have hs := placed_total h.regular h.moments Δ 0 unit
  have hi := reflected_isometry h.regular.products h.covariance 0 unit
  have hc := Stress.Shear.Net.Window.cross h.regular.products h.moments
    h.covariance h.conformal 0 unit
  refine (inclusion_dense hs).induction_on (p := fun y =>
    |⟪h.contract P,h.contract y⟫_ℝ| ≤ C * ‖y‖)
    Y (isClosed_le (by fun_prop) (by fun_prop)) fun p => ?_
  have hn : ‖Finsupp.linearCombination ℝ W p‖ = ‖inclusion hs p‖ := by
    change ‖Finsupp.linearCombination ℝ W p‖ =
      ‖Finsupp.linearCombination ℝ (placed h.regular.products Δ 0 unit) p‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    simp only [W,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right,hi]
  have hp : ⟪h.contract P,h.contract (inclusion hs p)⟫_ℝ =
      ⟪X,Finsupp.linearCombination ℝ W p⟫_ℝ := by
    change ⟪h.contract P,linear hs V (inclusion hs p)⟫_ℝ = _
    rw [linear_apply hs hi hc]
    simp only [W,Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,
      real_inner_smul_right,← h.cross,he]
  rw [hp,← hn]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic
end
